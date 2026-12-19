import LeanGen.VerifiedCCde.Effects.Control

/-! The two C translations of `while_` share one fuel induction. A successful
guard reaches the next body entry, and entering the block pays for exactly
one iteration. The body may itself contain loops or stop in a nested loop. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Effects
open LeanGen.Effects Preservation LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic
open Cde (Region Dim)
open CdeTop.Operations (Derives)

variable {E : Family} {S H : Type} {host : Host E H} {rel : S → H → Prop}
    {env : Dim.Env} {R : Relation env} {ρ : Region}

private theorem observe_while {w : World} {α : Type} {test : Test α}
    {body : α × S → Computation E (Unit × α × S)}
    (head exit : α → Config → Prop)
    (guard : ∀ s h i c, rel h i → head s c →
      Runs w (test s) (fun b => if b then
        AtBody w (Checks w host i (body (s,h)) (fun y j d => rel y.2.2 j ∧ head y.2.1 d))
        else exit s) c)
    {s : α} {h : S} {i : H} {c : Config} (related : rel h i) (start : head s c) :
    Checks w host i ⟨fun fuel => runWhile test body fuel (s,h)⟩
      (fun y j d => rel y.2.2 j ∧ exit y.2.1 d) c := by
  intro fuel
  change Observes _ _ _ _ (runWhile test body fuel (s,h)) _ _
  induction fuel using Nat.strongRecOn generalizing s h i c with
  | ind fuel ih =>
    have step := guard s h i c related start
    rw [runWhile.eq_def]
    dsimp only
    cases eq : test s with
    | error err =>
      rw [eq] at step
      apply Observes.lift
      cases err <;> exact step
    | ok b =>
      rw [eq] at step
      cases b with
      | false =>
        apply Observes.lift
        exact Reaches.mono step fun _ done => ⟨related,done⟩
      | true =>
        simp only [↓reduceIte,Runs] at step
        cases fuel with
        | zero =>
          refine ⟨Nat.le_refl _,fun _ => rfl,?_⟩
          exact step.mono fun _ boundary => ⟨boundary.1,boundary.2.mono fun _ _ => trivial⟩
        | succ n =>
          apply Observes.enter
          apply step.mono
          intro d boundary
          refine ⟨boundary.1,boundary.2.mono ?_⟩
          intro q runs
          apply (runs n).bind
          rintro ⟨_,s',h'⟩ i' c' ⟨same,back⟩
          exact ih _ (Nat.lt_succ_of_le (Nat.sub_le ..)) same back

theorem Valid.whileLoop {p a} {x : LeanGen.Effects.Stmt E S env ρ .unit} {b : Stm ρ .unit}
    (test : Derives R (.exp ρ .bool) p a) (body : Valid host rel R x b) :
    Valid host rel R ((evaluator E S env).while_ p x) (backend.while_ a b) := by
  refine ⟨fun fixed => Builds.loop (static test fixed) (body.growth fixed),?_⟩
  intro M Γ s u names P svc dom code space _
  obtain ⟨pred,g,d,guard,built,out⟩ := loop_shape (test := a.run) (body := b.run) code
  have front : Growth (inner s) g := static test dom.fixed guard
  have rest : Growth (inner (restored s g)) d := body.growth dom.fixed built
  have captures := space.left (Extends.emit out).growth
  have slots := captures.left rest.restore
  have loopSpace := captures.right front.restore
  have app : Appends s u [whileStmt g.block pred d.block] := emit_ok (s := restored (restored s g) d) out
  rw [app.emitted]
  have cond := fun bs st => (dom.withScope g bs).captured.expression test guard slots.nested st
  intro st h i hi start state tail k stk
  let I := HoldsState env M Γ ρ P
  let cont := Cont.seq tail k
  apply Checks.of_exec
  refine exec_nullSeq (.done ?_)
  refine observe_while (test := p) (body := x)
    (fun s => atStatement I s (whileStmt g.block pred d.block) cont stk)
    (fun s => atStatement I s .null cont stk) ?_ hi ⟨start,rfl,state⟩
  rintro t h' j _ related ⟨f,rfl,inv⟩
  unfold whileStmt
  split
  · rename_i empty
    have eq : g.block.statements = (inner s).block.statements := by
      simpa [inner,Array.isEmpty_iff] using empty
    obtain ⟨ids,namesEq,_,none⟩ := front.added
    have noVars : g.block.names.toList = [] := by simpa [inner,none eq] using namesEq
    have occ : Occupied M.world M.base f g.block.names.toList [] := noVars ▸ .nil
    obtain ⟨z,hz,val⟩ := (cond [] t).empty eq ⟨⟨inv.1,occ⟩,inv.2⟩
    rw [hz]
    apply (Flag.evaluates val.now).whileTest
    cases z with
    | false => exact Runs.ok ⟨f,rfl,inv⟩
    | true =>
      let loopK := Cont.loopWhile pred d.block.stmt cont
      have run := body.block svc (dom.advance front.restore) built loopSpace
        t h' j related f inv loopK stk
      refine Runs.ok ⟨⟨f,d.block,loopK,stk,rfl,trivial⟩,run.mono ?_⟩
      intro _ checks
      apply checks.after
      rintro y l _ ⟨same,z,rfl,post⟩
      exact Reaches.of_exec (only_nullWhile.exec (.done ⟨same,z,rfl,post⟩))
  · let code := guardedBody g.block pred d.block.stmt
    let loopK := Cont.loopWhile (boolean true) code cont
    apply (Evaluates.boolean true).whileTest
    simp only [↓reduceIte]
    obtain ⟨act,mem,bs,alloc,entry⟩ := dom.enter front slots inv
    apply Runs.of_exec
    refine exec_block alloc (.done ?_)
    obtain ⟨_,steps,app,exec⟩ := cond bs t
    have eq : g.block.statements.toList = steps := by simpa [Appends,inner] using app
    simp only [guardedBody, Array.toList_push, List.append_assoc, List.cons_append, List.nil_append,eq]
    refine (exec _ entry [.ite pred .null .break,d.block.stmt] (.endBlock bs loopK) stk).after ?_
    rintro z _ ⟨q,rfl,ready,_,val⟩
    apply Runs.of_exec (out := .ok ()) (post := fun _ => _)
    refine exec_nullSeq (.done ((Flag.evaluates val.now).ite ?_))
    cases z with
    | false => exact break_guard ⟨q.release bs,rfl,dom.leave front slots ready⟩
    | true =>
      apply Runs.of_exec
      refine exec_nullSeq (.done ?_)
      have extra := loopSpace.addNames (extra := g.block.names.toList)
        (fun id mem => (front.captured.fresh _ mem).prior)
      let innerK := Cont.seq [] (.endBlock bs loopK)
      have run := body.block svc ((dom.advance front.restore).withScope g bs) built extra
        t h' j related q ready innerK stk
      refine Runs.ok ⟨⟨q,d.block,innerK,stk,rfl,trivial⟩,run.mono ?_⟩
      intro _ checks
      apply checks.after
      rintro y l _ ⟨same,z,rfl,post⟩
      exact Reaches.of_exec (exec_nullSeqEnd (exec_nullEnd (only_nullWhile.exec
        (.done ⟨same,z.release bs,rfl,dom.leave front slots post⟩))))

end LeanGen.VerifiedCCde.Effects
