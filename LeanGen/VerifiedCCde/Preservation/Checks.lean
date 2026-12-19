import LeanGen.VerifiedCCde.Preservation.ArrayRead
import LeanGen.VerifiedCCde.Preservation.RuntimeCall

/-! A failed check takes the actual C call to abort. Successful checks leave
the entire store untouched, including the event history. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

variable {w : World} {f : Store} {p : Expr} {k : Cont} {stk : List Frame}
    {σ α : Type} {P : Invariant σ} {Q : Post α}

def abortType := FunType.mk (qual .void) [] false true
def abortStmt := Stmt.expr (callExpr "abort" abortType #[])
def checkStmt (p : Expr) := Stmt.ite p .null abortStmt

def AbortAvailable (w : World) (f : Store) : Prop :=
  ∃ b home, Imported w f "abort" abortType [] b home ∧
    Allowed w f.act (bindImport w f "abort" abortType home)
      (f.log ++ [.extCall "abort" []]) "abort" [] (.abort [])

theorem AbortAvailable.aborts (h : AbortAvailable w f) :
    Reaches w Aborted (f.atStmt abortStmt k stk) := by
  obtain ⟨_, _, link, allow⟩ := h
  have work := link.call (ec := .discard) (k := k) (stk := stk) (Q := Aborted)
    RuntimeArgs.empty notAsm_discard (fun _ => abort_response allow)
  exact (Reaches.of_exec (w := w) (Q := Reaches w Aborted)
    (only_exprS.exec (.done work))).bind (fun _ result => result)

theorem ensure_ok {s t : Context} (ok : ensure p s = .ok ((), t)) :
    t.block.names = s.block.names ∧ Appends s t [checkStmt p] ∧
    t.dimensions = s.dimensions ∧ t.locals = s.locals ∧ t.params = s.params ∧
    t.composites = s.composites := by
  change (requireFunction "abort" abortType >>= fun _ => emit (checkStmt p)) s = _ at ok
  obtain ⟨_, d, marked, emitted⟩ := bind_ok ok
  have app := emit_ok emitted
  change Except.ok ((), { d with block.statements := d.block.statements.push (checkStmt p) }) = _
    at emitted
  cases emitted
  change ((if s.imports.any (·.name == "abort") then pure ()
    else modify fun c : Context => { c with imports := c.imports.push (declaration "abort" abortType) })
      : Build Unit) s = _ at marked
  split at marked
  · obtain ⟨_, rfl⟩ := pure_ok marked
    exact ⟨rfl, app, rfl, rfl, rfl, rfl⟩
  · change Except.ok ((), { s with imports := s.imports.push (declaration "abort" abortType) }) = _
      at marked
    cases marked
    exact ⟨rfl, app, rfl, rfl, rfl, rfl⟩

theorem Command.check {eval : σ → Except Semantics.Fault α}
    (guard : ∀ s f, P s f → ∃ b, Flag w f p b ∧
      (b = true → ∃ v, eval s = .ok v ∧ ∀ k stk, Q v k stk (f.atStmt .null k stk)) ∧
      (b = false → eval s = .error .outOfBounds ∧ AbortAvailable w f)) :
    Command w P (checkStmt p) eval Q := by
  intro s f pre k stk
  obtain ⟨b, test, yes, no⟩ := guard s f pre
  apply test.evaluates.ite
  cases b
  · obtain ⟨fail, runtime⟩ := no rfl
    rw [fail]
    exact runtime.aborts
  · obtain ⟨v, eq, post⟩ := yes rfl
    rw [eq]
    exact Runs.ok (post k stk)

theorem Segment.checked {eval : σ → Except Semantics.Fault α} {R : Invariant α}
    (guard : ∀ s f, P s f → ∃ b, Flag w f p b ∧
      (b = true → ∃ v, eval s = .ok v ∧ R v f) ∧
      (b = false → eval s = .error .outOfBounds ∧ AbortAvailable w f)) :
    Segment w P [checkStmt p] eval (resume R) := by
  refine Command.singleton (Command.check ?_)
  intro s f pre
  obtain ⟨b, test, yes, no⟩ := guard s f pre
  refine ⟨b, test, ?_, no⟩
  intro good
  obtain ⟨_, eq, value⟩ := yes good
  exact ⟨_, eq, fun _ _ => ⟨f, rfl, value⟩⟩

end LeanGen.VerifiedCCde.Preservation
