import LeanGen.VerifiedCCde.Preservation.Execution

/-! Loop induction for the unbounded Cde evaluator. A loop invariant relates
source stores to actual C configurations. In particular it may depend on the
current activation, memory, or event history. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open Semantics (Fault)
variable {w : World} {α σ : Type} {c : Config}

theorem Advances.thenRuns {P : Config → Prop} {out : Except Fault α} {post : α → Config → Prop}
    (h : Advances w P c) (k : ∀ s, P s → Runs w out post s) : Runs w out post c :=
  (Reaches.step h.1 (fun l d hd => (h.2 l d hd).1)
    (fun l d hd => .done (Q := P) (h.2 l d hd).2)).thenRuns k

abbrev Test (σ : Type) := σ → Except Fault Bool
abbrev Action (σ : Type) := σ → Except Fault (Unit × σ)

/-- A single pass either exits, or supplies the next source store. -/
def pass (test : Test σ) (body : Action σ) (s : σ) : Except Fault (Option σ) := do
  if ← test s then return some (← body s).2 else return none

def afterPass (back : σ → Config → Prop) (exit : Unit × σ → Config → Prop) (s : σ) :
    Option σ → Config → Prop
  | none => exit ((), s)
  | some t => back t

section While
variable {test : Test σ} {body : Action σ} {head back : σ → Config → Prop}
  {exit : Unit × σ → Config → Prop}
  (one : ∀ s c, head s c → Runs w (pass test body s) (afterPass back exit s) c)
  (again : ∀ s c, back s c → Advances w (head s) c)
include one

include again in
private theorem finite_passes {s : σ} {out}
    (t : Semantics.WhileTrace test body s out) (start : head s c) :
    Runs w out exit c := by
  induction t generalizing c with
  | stop ht =>
    have h := one _ _ start
    simpa [pass, ht, afterPass, Runs] using h
  | @testFault _ f ht =>
    have h := one _ _ start
    cases f <;> simp [pass, ht, Runs] at h ⊢ <;> exact h
  | @bodyFault _ f ht hb =>
    have h := one _ _ start
    cases f <;> simp [pass, ht, hb, Runs] at h ⊢ <;> exact h
  | step ht hb _ ih =>
    have h := one _ _ start
    simp [pass, ht, hb, Runs, afterPass] at h
    exact h.thenRuns fun d hd => (again _ d hd).thenRuns fun e he => ih he

private def DivergingHead (test : Test σ) (body : Action σ) (back : σ → Config → Prop)
    (c : Config) : Prop :=
  ∃ s, back s c ∧ Semantics.whileLoop test body s = .error .diverged

private theorem divergent_pass {s : σ} (start : head s c)
    (diverges : Semantics.whileLoop test body s = .error .diverged) :
    Reaches w (fun d => DivergingHead test body back d ∨ Forever w d) c := by
  have h := one _ _ start
  rw [Semantics.whileLoop.eq_1] at diverges
  cases ht : test s with
  | error f =>
    simp [ht] at diverges
    subst f
    exact .done (.inr (by simpa [pass, ht, Runs] using h))
  | ok b =>
    cases b with
    | false => simp [ht] at diverges
    | true =>
      cases hb : body s with
      | error f =>
        simp [ht, hb] at diverges
        subst f
        exact .done (.inr (by simpa [pass, ht, hb, Runs] using h))
      | ok pair =>
        obtain ⟨_, next⟩ := pair
        simp [ht, hb] at diverges
        simp [pass, ht, hb, Runs, afterPass] at h
        exact h.mono fun _ hd => .inl ⟨next, hd, diverges⟩

include again

/-- No termination hypothesis or loop budget. For divergence, the back edge
takes a step before the coinduction hypothesis can be reused. -/
theorem while_runs {s : σ} (start : head s c) :
    Runs w (Semantics.whileLoop test body s) exit c := by
  by_cases div : Semantics.whileLoop test body s = .error .diverged
  · rw [div]
    have repeats : ∀ d, DivergingHead test body back d → Forever w d := by
      intro d hd
      refine Forever.loop (DivergingHead test body back) ?_ hd
      rintro e ⟨t, ht, hdiv⟩
      exact (again t e ht).mono fun _ hs => divergent_pass one hs hdiv
    exact (divergent_pass one start div).forever fun d hd => hd.elim (repeats d) id
  · exact finite_passes one again (Semantics.whileLoop_trace rfl div) start

end While

/-- Counted loops evaluate their endpoints once, skip empty and reversed
intervals, and propagate any fault or divergence of a body iteration. -/
theorem counted_runs {body : Nat → Action σ} {lo hi : Nat}
    (head : Nat → σ → Config → Prop) {exit : Unit × σ → Config → Prop}
    (finish : ∀ i, lo ≤ i → hi ≤ i → ∀ s c, head i s c → Reaches w (exit ((), s)) c)
    (step : ∀ i, lo ≤ i → i < hi → ∀ s c, head i s c →
      Runs w (body i s) (fun y => head (i + 1) y.2) c)
    {s : σ} (start : head lo s c) :
    Runs w (Semantics.loop body lo (hi - lo) s) exit c := by
  suffices ∀ n i, lo ≤ i → n = hi - i → ∀ s c, head i s c →
      Runs w (Semantics.loop body i n s) exit c from
    this _ _ (by omega) rfl _ _ start
  intro n
  induction n with
  | zero =>
    intro i le eq t d h
    exact finish i le (by omega) t d h
  | succ n ih =>
    intro i le eq t d h
    rw [Semantics.loop]
    exact (step i le (by omega) t d h).bind fun y e he =>
      ih (i + 1) (by omega) (by omega) y.2 e he

end LeanGen.VerifiedCCde.Preservation
