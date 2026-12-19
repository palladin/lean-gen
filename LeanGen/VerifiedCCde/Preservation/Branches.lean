import LeanGen.VerifiedCCde.Preservation.Block

/-! Conditionals and both generated while-loop forms, with arbitrary Cde
statements in their nested blocks and fresh storage on each iteration. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Cde (Region Dim)
open CdeTop.Operations (Derives)
variable {env : Dim.Env} {R : Relation env} {ρ : Region}
    {s u : Context} {test : Build Expr} {body : Build Unit}

theorem loop_shape (h : loop test body s = .ok ((),u)) :
    ∃ p g d, test (inner s) = .ok (p,g) ∧ body (inner (restored s g)) = .ok ((),d) ∧
      emit (whileStmt g.block p d.block) (restored (restored s g) d) = .ok ((),u) := by
  unfold loop at h
  obtain ⟨⟨p,_⟩,_,first,rest⟩ := bind_ok h
  obtain ⟨g,hg,rfl,rfl⟩ := capture_ok first
  obtain ⟨⟨⟨⟩,_⟩,_,step,out⟩ := bind_ok rest
  obtain ⟨d,hd,rfl,rfl⟩ := capture_ok step
  refine ⟨p,g,d,hg,hd,?_⟩
  unfold whileStmt
  split <;> rename_i cond <;> simp only [cond,Bool.false_eq_true,↓reduceIte] at out <;> exact out

theorem Statement.branch {p a x b y c}
    (test : Derives R (.exp ρ .bool) p a)
    (yes : Derives R (.stm ρ .unit) x b) (no : Derives R (.stm ρ .unit) y c)
    (l : Statement R x b) (r : Statement R y c) :
    Statement R ((Source env).if_ p x y) (backend.if_ a b c) := by
  intro M Γ s u names P dom code space _
  change (do VerifiedCCde.branch (← a.run) b.run c.run : Build Unit) s = _ at code
  obtain ⟨pred,o,guard,rest⟩ := bind_ok code
  unfold VerifiedCCde.branch at rest
  obtain ⟨⟨⟨⟩,_⟩,_,first,rest⟩ := bind_ok rest
  obtain ⟨d,hd,rfl,rfl⟩ := capture_ok first
  obtain ⟨⟨⟨⟩,_⟩,_,second,out⟩ := bind_ok rest
  obtain ⟨m,hm,rfl,rfl⟩ := capture_ok second
  have front : Growth s o := static test dom.fixed guard
  have left : Growth (inner o) d := static yes dom.fixed hd
  have right : Growth (inner (restored o d)) m := static no dom.fixed hm
  have last := (Extends.emit (s := restored (restored o d) m) out).growth
  have more := left.restore.trans right.restore
  have slots := (space.right front).left last
  have trueRun := l.block yes (dom.advance front) hd (slots.left right.restore)
  have falseRun := r.block no ((dom.advance front).advance left.restore) hm (slots.right left.restore)
  have app : Appends o u [.ite pred d.block.stmt m.block.stmt] :=
    emit_ok (s := restored (restored o d) m) out
  intro st f pre tail cont stk
  have cond := dom.expression test guard (space.left (more.trans last)) st
  rw [(cond.appended.trans app).emitted,List.append_assoc]
  refine cond.thenRun (g := fun z => if z then x st else y st) pre ?_
  intro z g _ inv _ val
  apply Runs.of_exec
  refine exec_nullSeq (.done ((Flag.evaluates val).ite ?_))
  cases z with
  | true => exact trueRun st g inv _ _
  | false => exact falseRun st g inv _ _

theorem Statement.whileLoop {p a x b}
    (test : Derives R (.exp ρ .bool) p a) (step : Derives R (.stm ρ .unit) x b)
    (body : Statement R x b) :
    Statement R ((Source env).while_ p x) (backend.while_ a b) := by
  intro M Γ s u names P dom code space _
  obtain ⟨pred,g,d,guard,built,out⟩ := loop_shape (test := a.run) (body := b.run) code
  have front : Growth (inner s) g := static test dom.fixed guard
  have rest : Growth (inner (restored s g)) d := static step dom.fixed built
  have captures := space.left (Extends.emit out).growth
  have slots := captures.left rest.restore
  have loopSpace := captures.right front.restore
  have app : Appends s u [whileStmt g.block pred d.block] := emit_ok (s := restored (restored s g) d) out
  rw [app.emitted]
  have cond := fun bs st => (dom.withScope g bs).captured.expression test guard slots.nested st
  apply Command.singleton
  change Command M.world _ (whileStmt g.block pred d.block)
    (Semantics.whileLoop p x) (resume (updated (HoldsState env M Γ ρ P)))
  unfold whileStmt
  split
  · rename_i empty
    have eq : g.block.statements = (inner s).block.statements := by simpa [inner,Array.isEmpty_iff] using empty
    obtain ⟨ids,namesEq,_,none⟩ := front.added
    have noVars : g.block.names.toList = [] := by simpa [inner,none eq] using namesEq
    apply Command.whileDirect
    · intro st f inv
      have occ : Occupied M.world M.base f g.block.names.toList [] := noVars ▸ .nil
      obtain ⟨z,hz,val⟩ := (cond [] st).empty eq ⟨⟨inv.1,occ⟩,inv.2⟩
      exact ⟨z,hz,Flag.evaluates val.now⟩
    · exact fun st f h => body.block step (dom.advance front.restore) built loopSpace st f h.1
  · let I := innerState env M Γ ρ P g
    let J := fun bs (z : Bool × ρ.denoteIn env) f => I bs z.2 f ∧ Flag M.world f pred z.1
    refine Command.whileGuarded (g := g.block) I J (fun _ _ h => dom.enter front slots h)
      ?_ (fun _ _ _ _ h => h.2.evaluates) (fun _ _ _ h => dom.leave front slots h.1) ?_
    · intro bs st f pre tail k stk
      obtain ⟨_,code,app,exec⟩ := cond bs st
      have eq : g.block.statements.toList = code := by simpa [Appends,inner] using app
      rw [eq]
      refine (exec f pre tail k stk).map ?_
      rintro z _ ⟨h,rfl,post,_,val⟩
      exact ⟨h,rfl,post,val.now⟩
    · intro bs st f ready k stk
      have extra := loopSpace.addNames (extra := g.block.names.toList)
        (fun id mem => (front.captured.fresh _ mem).prior)
      have run := body.block step ((dom.advance front.restore).withScope g bs) built extra
      refine (run st f ready.1 k stk).mono ?_
      rintro y _ ⟨h,rfl,post⟩
      exact ⟨h,rfl,dom.leave front slots post⟩

end LeanGen.VerifiedCCde.Preservation
