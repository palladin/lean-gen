import LeanGen.VerifiedCCde.Preservation.Checks

/-! An expression emits a statement prefix and leaves a read-only C operand.
The postcondition remembers both the source state and the operand's value. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Semantics (Fault)

def prepared {σ α : Type} (R : Invariant σ) (v : Store → α → Prop) : Invariant (α × σ) :=
  fun x f => R x.2 f ∧ v f x.1

def Yields {σ α : Type} (w : World) (P : Invariant σ) (s t : Context)
    (x : σ → Except Fault α) (R : Invariant σ) (v : Store → α → Prop) : Prop :=
  ∃ code, Appends s t code ∧
    Segment w P code (fun st => (x st).map (fun a => (a, st))) (resume (prepared R v))

variable {σ α β : Type} {w : World} {P R S : Invariant σ} {s t u : Context}
    {x : σ → Except Fault α} {v : Store → α → Prop} {z : Store → β → Prop}

theorem Yields.immediate (h : ∀ st f, P st f → ∃ a, x st = .ok a ∧ v f a) :
    Yields w P s s x P v := by
  refine ⟨[], .refl _, ?_⟩
  intro st f pre tail k stk
  obtain ⟨_, eq, value⟩ := h st f pre
  simp only [eq]
  exact Runs.ok ⟨_, rfl, pre, value⟩

theorem Yields.map (h : Yields w P s t x R v) (g : σ → α → β)
    (rule : ∀ st f a, R st f → v f a → z f (g st a)) :
    Yields w P s t (fun st => do return g st (← x st)) R z := by
  obtain ⟨code, app, run⟩ := h
  refine ⟨_, app, ?_⟩
  intro st f pre tail k stk
  have work := run st f pre tail k stk
  dsimp only at work ⊢
  cases eq : x st with
  | error err =>
    rw [eq] at work
    cases err <;> exact work
  | ok a =>
    rw [eq] at work
    refine Reaches.mono work ?_
    rintro c ⟨d, rfl, frame, value⟩
    exact ⟨_, rfl, frame, rule st d a frame value⟩

theorem Yields.bind (h : Yields w P s t x R v) {g : α → σ → Except Fault β}
    (next : ∃ code, Appends t u code ∧ Segment w (prepared R v) code
      (fun p => (g p.1 p.2).map (fun b => (b,p.2))) (resume (prepared S z))) :
    Yields w P s u (fun st => x st >>= fun a => g a st) S z := by
  obtain ⟨_, app, run⟩ := h
  obtain ⟨_, more, step⟩ := next
  refine ⟨_, app.trans more, ?_⟩
  have eq : (fun st => ((x st >>= fun a => g a st).map fun b => (b,st))) =
      fun st => ((x st).map fun a => (a,st)) >>= fun p => (g p.1 p.2).map fun b => (b,p.2) := by
    funext st
    cases x st <;> rfl
  rw [eq]
  exact run.bind step

theorem Yields.ret {k : Cde.Scalar} {eval : σ → Except Fault k.denote} {e : Expr}
    (h : Yields w P s t eval R (fun f => ScalarValue w f e k))
    (ok : emit (.ret (some e)) t = .ok ((), u)) :
    ∃ code, Appends s u code ∧ Segment w P code (fun st => do return (← eval st, st)) (returned k R) := by
  obtain ⟨_, app, prelude⟩ := h
  exact ⟨_, app.trans (emit_ok ok), Segment.returning prelude
    (fun _ _ h => ⟨h.1, h.2.evaluates⟩)⟩

theorem Yields.check {e : Expr} {test : σ → Except Fault Bool}
    (h : Yields w P s t test R (fun f => Flag w f e))
    (ok : ensure e t = .ok ((), u))
    (runtime : ∀ st f, R st f → AbortAvailable w f) :
    Yields w P s u (fun st => do if ← test st then return () else throw .outOfBounds)
      R (fun _ _ => True) := by
  apply h.bind (g := fun b _ => if b then .ok () else .error .outOfBounds)
  refine ⟨_, (ensure_ok ok).2.1, Segment.checked ?_⟩
  rintro ⟨b, st⟩ f ⟨pre, flag⟩
  refine ⟨b, flag, ?_, ?_⟩
  · intro hb; cases b <;> first | contradiction | exact ⟨_, rfl, pre, trivial⟩
  · intro hb; cases b <;> first | contradiction | exact ⟨rfl, runtime st f pre⟩

end LeanGen.VerifiedCCde.Preservation
