import LeanGen.VerifiedCCde.Effects.Control

/-! A counted loop issues its requests in iteration order. The cursor update
is part of the compiled block, after the last request of that iteration. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Effects
open LeanGen.Effects Preservation LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic
open Cde (Region Ty Dim)

variable {E : Family} {S H : Type} {host : Host E H} {rel : S → H → Prop}
    {env : Dim.Env} {R : Relation env} {ρ : Region} {t : Ty}
open VerifiedCC.Spike (AByte)

variable {M : Session} {Γ : Atlas} {s d last : Context} {names : List String} {P : Assertion}
    {i stop : LocalVar} {ib sb j hi : Nat}

theorem Valid.iteration (dom : Domain M Γ ρ R s names P) (grow : Growth s d)
    (cells : LoopCells M s d i stop ib sb) (lt : j < hi) (arg : t.denoteIn env)
    (size : ∀ f, SizeValue M.world f (read (varExpr i)) j →
      MeaningOf env Γ M.world t f (read (varExpr i)) arg)
    {a : LeanGen.Effects.Stmt E S env ρ .unit} {b : Stm ρ .unit}
    (body : Valid host rel (R.bind (σ := ρ) (t := t) (fun _ => .ok arg) ⟨pure (read (varExpr i))⟩) a b)
    (built : b.run (inner d) = .ok ((),last)) (area : Span M names d (restored d last)) :
    Services M.world M.base M.root M.final host →
    ∀ st h z, rel h z → ∀ f, HoldsState env M Γ ρ P st f → Counters M.world f i stop ib sb j hi →
    ∀ k stk, Checks M.world host z (a (st,h)) (fun y z' cfg => rel y.2.2 z' ∧
      atStatement (fun st f => HoldsState env M Γ ρ P st f ∧ Counters M.world f i stop ib sb (j+1) hi)
        y.2.1 .null k stk cfg) (f.atStmt (withIncrement last.block (varExpr i)).stmt k stk) := by
  intro svc st h z related start pre cnt k stk
  have bound := (dom.counting (j := j) (hi := hi) grow cells).bind (r := ρ) (t := t) arg
    (read (varExpr i)) (fun _ pre g keep => size g (cells.keep pre.2 keep).index)
  have gen : Growth (inner d) last := body.growth bound.fixed built
  obtain ⟨act,mem,ids,alloc,entry⟩ := bound.enter (st := st) (f := start) gen area
    ⟨⟨pre.1,cnt⟩,pre.2⟩
  apply Checks.of_exec
  refine exec_block alloc (.done ?_)
  have result := body.runs svc (bound.withScope last ids).captured built area.nested .unit
    st h z related _ entry [increment (varExpr i)] (.endBlock ids k) stk
  rw [show emitted (inner d) last = last.block.statements.toList by simp [emitted,inner]] at result
  simp only [withIncrement,Array.toList_push]
  apply result.after
  rintro ⟨_,st',h'⟩ z' _ ⟨same,f,rfl,⟨⟨⟨valid,counter⟩,occ⟩,stack⟩⟩
  have act := (dom.workspace.working f valid).act
  have left := occ.separate act counter.cursor.bound (fun mem =>
    (gen.captured.fresh _ mem).excludes cells.left.prior)
  have right := occ.separate act counter.limit.bound (fun mem =>
    (gen.captured.fresh _ mem).excludes cells.right.prior)
  have fresh := dom.later (i := i) (d := d) valid cells.left cells.cursor counter.cursor.bound
  have after := dom.writeFresh (st := st') ⟨valid,stack⟩ cells.cursor fresh 8 (j+1 : Nat)
  have done : HoldsState env M Γ ρ P st' ((f.write ib 8 (j+1 : Nat)).release ids) := by
    refine (dom.advance grow).leave gen area ⟨⟨after.1,?_⟩,after.2⟩
    have eq : f.write ib 8 (j+1 : Nat) =
        f.replace ib ((bytesOfInt 8 (j+1 : Nat)).map AByte.int) :=
      congrArg (fun m => {f with mem := m}) Store.write_mem
    rw [eq]
    exact occ.retain (fun _ _ _ slot => slot.change ..)
  have add := counter.index.succ counter.bound lt
  apply Runs.of_exec (out := .ok ()) (post := fun _ => _)
  refine exec_nullSeq (.done (counter.cursor.storeComputed add.val add.fits
    (out := .ok ()) (post := fun _ => _) ?_))
  exact Reaches.of_exec (exec_nullSeqEnd (exec_nullEnd
    (.done ⟨same,_,rfl,done,(counter.next lt).release left right⟩)))

theorem counted {w : World} {α : Type} {I : Invariant α} {block : Block}
    (body : Nat → α × S → Computation E (Unit × α × S))
    (step : ∀ j, j < hi → ∀ st h z, rel h z → ∀ f, I st f → Counters w f i stop ib sb j hi →
      ∀ k stk, Checks w host z (body j (st,h)) (fun y z' cfg => rel y.2.2 z' ∧
        atStatement (fun st f => I st f ∧ Counters w f i stop ib sb (j+1) hi)
          y.2.1 .null k stk cfg) (f.atStmt block.stmt k stk))
    (low : Nat) (st : α) (h : S) (z : H) (related : rel h z)
    (f : Store) (pre : I st f) (cnt : Counters w f i stop ib sb low hi)
    (k : Cont) (stk : List Frame) :
    Checks w host z (Semantics.loop body low (hi-low) (st,h)) (fun y z' cfg => rel y.2.2 z' ∧
      atStatement I y.2.1 .null k stk cfg) (f.atStmt (loopStmt i stop block) k stk) := by
  generalize eq : hi - low = n
  induction n generalizing st low f h z with
  | zero =>
    apply Checks.pre (fun _ => (cnt.index.lt cnt.bound).whileTest)
    have ge : ¬low < hi := by omega
    simp only [decide_eq_true_eq,ge,↓reduceIte]
    exact Checks.ok ⟨related,f,rfl,pre⟩
  | succ n ih =>
    have lt : low < hi := by omega
    apply Checks.pre (fun _ => (cnt.index.lt cnt.bound).whileTest)
    simp only [decide_eq_true_eq,lt,↓reduceIte]
    rw [Semantics.loop]
    refine Checks.bind (f := fun x => Semantics.loop body (low+1) n x.2)
      (step low lt st h z related f pre cnt _ _) ?_
    rintro ⟨_,st',h'⟩ z' _ ⟨same,g,rfl,inv,next⟩
    apply Checks.of_exec
    exact only_nullWhile.exec (.done (ih _ _ _ _ same g inv next (by omega)))

end LeanGen.VerifiedCCde.Effects
