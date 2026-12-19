import LeanGen.VerifiedCCde.Preservation.Statements

/-! The two while-loop shapes emitted by `VerifiedCCde.loop`. A pure guard
is the loop condition itself. A guard with a prelude is evaluated inside
a fresh block on every pass, including the final failed test. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

variable {w : World} {σ : Type} {P : Invariant σ} {p : Expr} {code : Stmt}
    {test : Test σ} {body : Action σ}

private def atBack (P : Invariant σ) (p : Expr) (code : Stmt) (k : Cont) (stk : List Frame)
    (s : σ) : Config → Prop :=
  atStatement P s .null (.loopWhile p code k) stk

private theorem restart {k : Cont} {stk : List Frame} {s : σ} {c : Config}
    (h : atBack P p code k stk s c) :
    Advances w (atStatement P s (.while p code) k stk) c := by
  obtain ⟨f, rfl, hf⟩ := h
  refine ⟨⟨none, f.atStmt (.while p code) k stk, ⟨.nullWhile, by simp [Store.atStmt]⟩, trivial⟩, ?_⟩
  rintro l ⟨st, log⟩ ⟨⟨mv, history⟩, _⟩
  obtain ⟨rfl, rfl⟩ := only_nullWhile.2 l st mv
  exact ⟨trivial, f, Prod.ext rfl (by simpa [Store.atStmt] using history), hf⟩

private theorem iterated
    (one : ∀ s f, P s f → ∀ k stk, Runs w (pass test body s)
      (afterPass (atBack P p code k stk) (fun x => resume (updated P) x k stk) s)
      (f.atStmt (.while p code) k stk)) :
    Command w P (.while p code) (Semantics.whileLoop test body) (resume (updated P)) := by
  intro s f pre k stk
  refine while_runs (head := fun t => atStatement P t (.while p code) k stk)
    (back := atBack P p code k stk) (test := test) (body := body)
    ?_ (fun _ _ h => restart h) (s := s) ⟨f, rfl, pre⟩
  rintro t _ ⟨d, rfl, hd⟩
  exact one t d hd k stk

theorem Command.whileDirect
    (guard : ∀ s f, P s f → ∃ b, test s = .ok b ∧ Evaluates w f p (flagValue b))
    (step : Command w (fun s f => P s f ∧ test s = .ok true) code body (resume (updated P))) :
    Command w P (.while p code) (Semantics.whileLoop test body) (resume (updated P)) := by
  apply iterated
  intro s f pre k stk
  obtain ⟨b, hv, cond⟩ := guard s f pre
  apply cond.whileTest
  cases b with
  | false =>
    simp only [pass, hv, Semantics.bind_ok, Bool.false_eq_true, ↓reduceIte, Semantics.pure_eq_ok]
    exact Runs.ok ⟨f, rfl, pre⟩
  | true =>
    have runs := step s f ⟨pre, hv⟩ (.loopWhile p code k) stk
    simp only [pass, hv, Semantics.bind_ok, ↓reduceIte]
    exact runs.bind fun y _ hy => Runs.ok hy

/-- Leaving the guard block with a break unwinds the entire sequence without
executing the loop body. The released identifiers come from the C continuation. -/
private theorem break_guard {k : Cont} {stk : List Frame} {bs : List Nat} {rest : List Stmt}
    {f : Store} {Q : Config → Prop} (h : Q ((f.release bs).atStmt .null k stk)) :
    Reaches w Q (f.atStmt .break (.seq rest (.endBlock bs (.loopWhile p code k))) stk) := by
  apply Reaches.of_exec
  refine Exec.det (.breakS (bs := bs) (k' := k) (by simp [Cont.breakOut])) ?_ (.done h)
  intro l t move
  cases move with
  | breakS hb =>
    simp [Cont.breakOut] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨rfl, rfl⟩

/-- Exact inner block used when the guard has a prelude. -/
def guardedBody (g : Block) (p : Expr) (code : Stmt) : Stmt :=
  .block g.names ((g.statements.push (.ite p .null .break)).push code)

theorem Command.whileGuarded {g : Block}
    (localState : List Nat → Invariant σ)
    (ready : List Nat → Invariant (Bool × σ))
    (entry : ∀ s f, P s f → ∃ a m bs,
      AllocLocals w.program f.act f.mem g.names.toList a m bs ∧ localState bs s ⟨a, m, f.log⟩)
    (guard : ∀ bs, Segment w (localState bs) g.statements.toList
      (fun s => (test s).map fun b => (b, s)) (resume (ready bs)))
    (eval : ∀ bs s b f, ready bs (b, s) f → Evaluates w f p (flagValue b))
    (stop : ∀ bs s f, ready bs (false, s) f → P s (f.release bs))
    (step : ∀ bs, Command w (fun s f => ready bs (true, s) f) code body
      (resume fun x f => P x.2 (f.release bs))) :
    Command w P (.while (boolean true) (guardedBody g p code))
      (Semantics.whileLoop test body) (resume (updated P)) := by
  apply iterated
  intro s f pre k stk
  let loopK := Cont.loopWhile (boolean true) (guardedBody g p code) k
  apply (Evaluates.boolean true).whileTest
  simp only [↓reduceIte]
  obtain ⟨a, m, bs, alloc, inner⟩ := entry s f pre
  apply Runs.of_exec
  refine exec_block alloc (.done ?_)
  have h := guard bs s _ inner [.ite p .null .break, code] (.endBlock bs loopK) stk
  simp only [guardedBody, Array.toList_push, List.append_assoc, List.cons_append, List.nil_append]
  cases ht : test s with
  | error err =>
    cases err <;> simp [pass, ht, Runs, Except.map, Store.atStmt, loopK] at h ⊢ <;> exact h
  | ok b =>
    simp only [ht, Except.map, Runs] at h
    refine h.thenRuns ?_
    rintro _ ⟨d, rfl, hd⟩
    apply Runs.of_exec
    refine exec_nullSeq (.done ?_)
    apply (eval bs s b d hd).ite
    cases b with
    | false =>
      simp only [pass, ht, Semantics.bind_ok, Bool.false_eq_true, ↓reduceIte, Semantics.pure_eq_ok]
      exact break_guard ⟨d.release bs, rfl, stop bs s d hd⟩
    | true =>
      simp only [pass, ht, Semantics.bind_ok, ↓reduceIte]
      apply Runs.of_exec
      refine exec_nullSeq (.done ?_)
      have work := step bs s d hd (.seq [] (.endBlock bs loopK)) stk
      refine work.bind ?_
      rintro x _ ⟨z, rfl, hz⟩
      exact Runs.of_exec (exec_nullSeqEnd (exec_nullEnd (.done (Runs.ok ⟨z.release bs, rfl, hz⟩))))

end LeanGen.VerifiedCCde.Preservation
