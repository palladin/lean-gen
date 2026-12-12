import LeanGen.Kraken.Preservation.Block

/-! Binding the abstract variables of an open derivation to the real words
stored by the parameter instructions. -/

set_option autoImplicit false
namespace LeanGen.AArch64
namespace Preservation

open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)
open KrakenCde (kernelOperations operand expressionAction statementAction resultAction)

variable {env : Dim.Env} {R S : Relation env} {g : World} {s u z : BuildState} {w : Words}
    {σ : Region} {t : Ty} {d : MachineData}

variable {args : List Actual} {name : String}

theorem Formals.aligned (h : Formals env R s args S u)
    (start : s.size = s.params.size * 8) : u.size = u.params.size * 8 := by
  induction h with
  | nil => exact start
  | scalar p _ ih =>
    obtain ⟨_, a, b⟩ := parameter_code p
    exact ih (by omega)
  | array _ p q _ ih =>
    obtain ⟨_, a, b⟩ := parameter_code p
    obtain ⟨_, c, d⟩ := parameter_code q
    exact ih (by dsimp only; omega)

theorem Formals.scope (h : Formals env R s args S u)
    (ctx : Scope g R s) : Scope g S u := by
  induction h with
  | nil => exact ctx
  | @scalar _ _ s v _ k _ a _ p _ ih =>
    obtain ⟨_, size, _⟩ := parameter_code p
    obtain ⟨r, _, _, rfl, rfl⟩ := parameter_ok p
    have e : Extends s (spill s (.scalar k) r) :=
      ⟨(parameter_code p).1, by omega, rfl, by right; dsimp [spill]; omega⟩
    exact ih ((ctx.advance e).bind (show s.size < s.size + 8 by omega))
  | @array R _ s v w _ k _ a b _ _ p q tail ih =>
    obtain ⟨_, size, _⟩ := parameter_code p
    obtain ⟨_, size', _⟩ := parameter_code q
    obtain ⟨_, _, _, va, _⟩ := parameter_ok p
    obtain ⟨_, _, _, vb, _⟩ := parameter_ok q
    subst a b
    let next := {w with dimensions := w.dimensions.push (.stack s.size)}
    have old : Scope g R next := by
      refine ⟨by dsimp [next]; have := ctx.aligned; omega,
        fun h => Nat.lt_of_lt_of_le (ctx.allocated h) (by dsimp [next]; omega), ?_, ?_, ctx.closed⟩
      · intro _ _ _ _ h
        obtain ⟨a, read, earlier⟩ := ctx.vars h
        exact ⟨_, read, earlier.mono (by dsimp [next]; omega)⟩
      · intro i val atDim
        simp only [next, Array.getElem?_push] at atDim
        split at atDim
        · cases atDim
          change s.size < w.size
          omega
        · rw [parameter_dims q, parameter_dims p] at atDim
          exact (ctx.dims atDim).mono (by dsimp [next]; omega)
    exact ih (old.bind (v := .stack v.size) (show v.size < w.size by omega))

theorem Formals.inputs (h : Formals env R s args S u)
    (passed : Passed g.c.initial.regs s.params.size args)
    (buffers : ∀ {k xs addr}, InputBuffer g.c.initial.regs k xs addr s.params.size args →
        InputBuffer g.c.initial.regs k xs addr 0 g.args)
    (free : ∀ i, ¬g.mutableWord i) (start : s.size = s.params.size * 8)
    (fits : u.size ≤ g.c.final.size)
    (stored : ∀ i < u.params.size, w i = arg g.c.initial.regs i)
    (rel : Bindings g R w) (ds : Dims env g s.dimensions w) :
    Bindings g S w ∧ Dims env g u.dimensions w := by
  have stop := h.aligned start
  have room : u.params.size ≤ g.c.capacity := by have := g.c.space; omega
  clear fits stop
  induction h with
  | nil => exact ⟨rel, ds⟩
  | @scalar R S s a t k x v rest p tail ih =>
    obtain ⟨_, size, params⟩ := parameter_code p
    obtain ⟨_, _, _, rfl, _⟩ := parameter_ok p
    obtain ⟨bits, passed'⟩ := passed
    have aligned : a.size = a.params.size * 8 := by omega
    have live : s.params.size < t.params.size := by
      have := tail.aligned aligned
      have := tail.prefixCode.2
      omega
    have read : Holds g.c w (.stack s.size) (k.toBits x).toUInt64 := by
      rw [start, ← bits, ← stored _ live]
      exact .slot (Nat.lt_of_lt_of_le live room)
    have val : Raw env g (.scalar k) x (k.toBits x).toUInt64 := by
      have fit : k.toBits x < UInt64.size := by
        apply Nat.lt_of_lt_of_le (k.toBits_lt x)
        cases k with
        | int i => cases i <;> decide
        | _ => decide
      exact ⟨scalar_fits x, by rw [Runtime.decode, Nat.toUInt64,
        UInt64.toNat_ofNat_of_lt' fit, Cde.Scalar.ofBits_toBits]⟩
    apply ih (by rw [params]; exact passed') _ aligned stored (rel.bind (free _) read val)
      (by rw [parameter_dims p]; exact ds) room
    intro k xs addr found
    rw [params] at found
    exact buffers (.base found)
  | @array R S s u v t k xs len ptr rest size p q tail ih =>
    obtain ⟨_, one, i₁⟩ := parameter_code p
    obtain ⟨_, two, i₂⟩ := parameter_code q
    obtain ⟨_, _, _, rfl, _⟩ := parameter_ok p
    obtain ⟨_, _, _, rfl, _⟩ := parameter_ok q
    obtain ⟨count, fits, _, passed'⟩ := passed
    have aligned : v.size = v.params.size * 8 := by omega
    have live : u.params.size < t.params.size := by
      have := tail.aligned aligned
      have h := tail.prefixCode.2
      dsimp only at h
      omega
    have read : Holds g.c w (.stack u.size) (arg g.c.initial.regs (s.params.size+1)) := by
      rw [← i₁, ← stored _ live, show u.size = u.params.size*8 by omega]
      exact .slot (Nat.lt_of_lt_of_le live room)
    have val : Raw env g (.array (.param v.dimensions.size) (.scalar k))
        (xs.toVector.cast size) (arg g.c.initial.regs (s.params.size+1)) := by
      change InputBuffer _ _ (xs.toVector.cast size).toArray _ _ _
      simpa using buffers (k := k) (xs := xs) (.here rfl)
    apply ih (by dsimp only; rw [i₂, i₁]; exact passed') _ aligned stored (rel.bind (free _) read val)
      _ room
    · intro k xs addr found
      dsimp only at found
      rw [i₂, i₁] at found
      exact buffers (.buffer found)
    · intro i a ha
      simp only [Array.getElem?_push] at ha
      split at ha
      · rename_i eq
        subst i
        cases ha
        refine ⟨free _, w s.params.size, ?_, ?_⟩
        · rw [start]
          exact .slot (by omega)
        · rw [stored _ (by omega), count, Nat.toUInt64, UInt64.toNat_ofNat_of_lt' fits, size]
      · rw [parameter_dims q, parameter_dims p] at ha
        exact ds _ _ ha


/-- Only the open statement interpretation remains after the arguments
have been put in scope. -/
def StatementSound : Prop :=
  ∀ {env : Dim.Env} {R : Relation env} {σ : Region} {t : Ty} {a b},
    Derives R (.stm σ t) a b → Statement R a b

theorem body_of_statement (proved : StatementSound) : BodyCorrect := by
  intro env k R s u a b ret name args m o extra rest c formals derived built placed fits runtime out passed
  let g : World := ⟨m, o, c, args, extra, rest, runtime, out, passed, fun _ => 0, fun _ => False, 0⟩
  have scope : Scope g R s := formals.scope
    ⟨rfl, fun h => False.elim h, fun h => False.elim h, by simp, fun h => False.elim h⟩
  have space := Forward.result (derived.interpret Forward.laws scope.stable) built
  unfold resultAction KrakenCde.result at built
  obtain ⟨v, t, action, rest⟩ := Build.bind_ok built
  cases v with
  | none => contradiction
  | some v =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj rest)
    have run := (proved derived).run scope action ⟨placed, fits⟩ rfl ()
    intro d hd
    obtain ⟨⟨w, hw, values⟩, regs, flags⟩ := hd
    have inside : c.inside d := by
      refine ⟨⟨w, hw⟩, regs ▸ rfl, ?_⟩
      simp only [Kraken.AArch64.AAPCS64.SavedRegs, regs, and_self]
    have bound : s.size ≤ g.c.final.size := Nat.le_trans space.size fits
    obtain ⟨bindings, ds⟩ := formals.inputs (g := g) passed (fun h => h) (fun _ h => h)
      rfl bound values ⟨fun h => False.elim h, fun h => False.elim h⟩ (by simp [Dims])
    have pre : Invariant g R s.dimensions .closed () d := ⟨inside, w, hw, bindings, ds, trivial⟩
    have actual := run d pre
    change Observes m ((a ()).map Prod.fst) _ _
    cases eq : a () with
    | error f =>
      rw [eq] at actual
      cases f <;> exact actual
    | ok y =>
      rw [eq] at actual
      refine eventually_weaken _ _ _ _ ?_ actual
      intro q hq
      obtain ⟨pc, w', state, _, _, _, raw, held, _, decoded⟩ := hq
      exact ⟨pc, state.1, w', raw, state.2.1, held, decoded⟩

theorem kernel_correct_of_statement (proved : StatementSound) {ps : List CdeTop.Param}
    {k : Cde.Scalar} (p : CdeTop.Kernel ps k) : KernelCorrect p :=
  kernel_correct_of_body (body_of_statement proved) p

end Preservation
end LeanGen.AArch64
