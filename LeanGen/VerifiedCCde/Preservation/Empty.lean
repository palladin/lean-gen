import LeanGen.VerifiedCCde.Preservation.Index

/-! If the emitted statement prefix is empty, the remaining expression has
to compute an ordinary value in the current store. Test the universally
quantified continuation with a break outside any enclosing loop. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Semantics (Fault)
variable {α : Type} {w : World} {P : Assertion} {base : Nat}
    {s t : Context} {f : Store} {x : Except Fault α} {V : Meaning α}

private def boundary (f : Store) := f.atStmt .null (.seq [.break] .stop) []
private def exhausted (f : Store) := f.atStmt .break (.seq [] .stop) []

private theorem hit : w.next (boundary f) none (exhausted f) :=
  ⟨⟨.nullSeq, by simp [boundary, exhausted, Store.atStmt]⟩, trivial⟩

private theorem stuck {l : Option Event} {d : Config} (h : w.next (exhausted f) l d) : False := by
  cases d
  obtain ⟨⟨step, _⟩, _⟩ := h
  unfold exhausted Store.atStmt at step
  cases step with
  | breakS hb => simp [Cont.breakOut] at hb

private theorem haltedAtBoundary {Q : Config → Prop} (never : ¬Q (exhausted f))
    (h : Reaches w Q (boundary f)) : Q (boundary f) := by
  cases h with
  | done post => exact post
  | step _ _ all =>
    cases all _ _ hit with
    | done post => exact absurd post never
    | step progress =>
      obtain ⟨_, _, step⟩ := progress
      exact False.elim (stuck step)

theorem Evaluation.empty (h : Evaluation w base P s t x V)
    (same : t.block.statements = s.block.statements) (pre : P f) :
    ∃ a, x = .ok a ∧ Durable base t V f a := by
  obtain ⟨_, code, app, run⟩ := h
  have none : Appends s t [] := by simp [Appends, same]
  cases app.unique none
  have work := run f pre [.break] .stop []
  cases eq : x with
  | ok a =>
    rw [eq] at work
    obtain ⟨g, atEnd, _, _, val⟩ := haltedAtBoundary (f := f) (w := w)
      (by rintro ⟨g, eq, _⟩; cases eq) work
    have sameStore : f = g := by
      cases f; cases g
      simp only [boundary, Store.atStmt, Prod.mk.injEq, State.stmt.injEq] at atEnd
      rcases atEnd with ⟨⟨_, _, rfl, _, rfl⟩, rfl⟩
      rfl
    exact ⟨a, rfl, sameStore.symm ▸ val⟩
  | error err =>
    rw [eq] at work
    cases err with
    | outOfBounds =>
      have halted := haltedAtBoundary (w := w) (f := f) (Q := Aborted) (by intro h; cases h.1) work
      cases halted.1
    | diverged =>
      have next := (Forever.unfold (w := w) (c := boundary f) work).2 _ _ hit
      obtain ⟨_, _, step⟩ := next.2.unfold.1
      exact False.elim (stuck step)
    | _ => exact False.elim work

theorem Evaluation.check {u : Context} {v : Except Fault Bool} {p : Expr}
    (guard : Evaluation w base P s t v (fun f => Flag w f p))
    {m : Context} (check : ensure p t = .ok ((),m))
    (runtime : ∀ f, P f → AbortAvailable w f)
    (value : Evaluation w base P m u x V) :
    Evaluation w base P s u (do if ← v then x else throw .outOfBounds) V := by
  obtain ⟨_, app, _, locals, _⟩ := ensure_ok check
  obtain ⟨le, code, rest, run⟩ := value
  have eq : t.locals.size = m.locals.size := by rw [locals]
  refine guard.bind (eq.symm ▸ le) (app.trans rest) ?_
  intro b f pre val tail k stk
  apply Runs.of_exec
  refine exec_nullSeq (.done (val.now.evaluates.ite ?_))
  cases b with
  | false => exact (runtime f pre).aborts
  | true =>
    have result := run f pre tail k stk
    rw [eq]
    exact result

theorem Rule.check {o : Context} {v : Except Fault Bool} {p a : Build Expr} {W : ValueRel α}
    (guard : Rule w base P o v p (Flag w)) (value : Rule w base P o x a W) :
    Rule w base P o (do if ← v then x else throw .outOfBounds)
      (do ensure (← p); a) W := by
  intro s t e vis ok
  obtain ⟨test, _, first, rest⟩ := bind_ok ok
  obtain ⟨_, _, check, result⟩ := bind_ok rest
  obtain ⟨left, ha⟩ := guard vis first
  obtain ⟨middle, abort⟩ := Extends.ensure check
  obtain ⟨right, hb⟩ := value (vis.advance (left.trans middle)) result
  exact ⟨(left.trans middle).trans right, fun res =>
    (ha (res.left (middle.trans right))).check check (res.abort (right.uses _ abort))
      (hb (res.right (left.trans middle)))⟩

end LeanGen.VerifiedCCde.Preservation
