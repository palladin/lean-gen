import LeanGen.VerifiedCCde.Preservation.Iteration

/-! Recover and initialise both hidden counter slots from their actual declarations. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Cde (Region Ty Dim)
open Semantics (Fault)
variable {env : Dim.Env} {M : Session} {Γ : Atlas} {ρ : Region}
    {R : Relation env} {s c d : Context} {names : List String} {P : Assertion}
    {a b : Expr} {i stop : LocalVar} {l r : Nat} {block : Block}

theorem Domain.counter (h : Domain M Γ ρ R s names P)
    (space : Span M names s (initialized s (localVar s a.ty l false) a))
    (align : alignment a.ty s = .ok (l,s)) {st : ρ.denoteIn env} {f : Store} {n : Nat}
    (pre : HoldsState env M Γ ρ P st f) (val : SizeValue M.world f a n) :
    ∃ b, M.base ≤ b ∧ Slot M.world f (localVar s a.ty l false) b 8 8 ∧
      HoldsState env M Γ ρ P st (f.write b 8 n) := by
  rw [val.type] at align space ⊢
  cases align
  obtain ⟨mem,decl,_⟩ := space.fresh rfl
  obtain ⟨b,slot⟩ := h.workspace.slots f pre.1 _ mem
  have work := h.workspace.working f pre.1
  exact ⟨b,slot.1,slot.slot M.lp (s := s) (work.declared decl),
    h.writeFresh pre slot.1 (work.act.fresh slot.1 (Nat.le_refl _) slot.bound) 8 n⟩

theorem Domain.startLoop {lo hi : ρ.denoteIn env → Except Fault Nat}
    {body : Nat → Action (ρ.denoteIn env)}
    (dom : Domain M Γ ρ R s names P)
    (lower : ∀ st, Evaluation M.world M.base (HoldsState env M Γ ρ P st) s c (lo st) (sizesAt M.world a))
    (beginI : i = localVar c word l false) (al : alignment word c = .ok (l,c))
    (upper : ∀ st, Evaluation M.world M.base (HoldsState env M Γ ρ P st) (initialized c i a) d
      (hi st) (sizesAt M.world b))
    (beginStop : stop = localVar d b.ty r false) (ar : alignment b.ty d = .ok (r,d))
    (first : Growth s c) (other : Growth (initialized c i a) d)
    (space : Span M names s (initialized d stop b))
    (loop : ∀ ib sb low high, LoopCells M s (initialized d stop b) i stop ib sb →
      (∃ st, hi st = .ok high) →
      Command M.world (fun st f => HoldsState env M Γ ρ P st f ∧ Counters M.world f i stop ib sb low high)
        (loopStmt i stop block) (Semantics.loop body low (high-low))
        (resume (updated (HoldsState env M Γ ρ P)))) :
    Segment M.world (HoldsState env M Γ ρ P)
      (emitted s c ++ [initSlot i a] ++ emitted (initialized c i a) d ++
        [initSlot stop b, loopStmt i stop block])
      (runCounted lo hi body) (resume (updated (HoldsState env M Γ ρ P))) := by
  subst i stop
  let i := localVar c word l false
  let stop := localVar d b.ty r false
  let u := initialized c i a
  let v := initialized d stop b
  have makeI : Growth c u := Growth.declare rfl _
  have makeStop : Growth d v := Growth.declare rfl _
  have top := (first.trans makeI).trans other
  have ii : InRange c.locals.size u.locals.size i.name :=
    ⟨_,Nat.le_refl _,by simp [u,initialized,declared],rfl⟩
  have jj : InRange d.locals.size v.locals.size stop.name :=
    ⟨_,Nat.le_refl _,by simp [v,initialized,declared],rfl⟩
  have left := ((space.left makeStop).left other).right first
  intro st f pre tail k stk
  simp only [List.append_assoc,List.cons_append,List.nil_append,runCounted]
  refine (lower st).thenRun pre ?_
  intro low g _ preI _ lv
  obtain ⟨ib,loI,slot,postI⟩ := (dom.advance first).counter (a := a) (l := l)
    (by rw [lv.type]; exact left) (by rw [lv.type]; exact al) preI lv
  rw [lv.type] at slot
  apply Runs.of_exec
  refine exec_nullSeq (.done (slot.initComputed lv.val ?_))
  refine (upper st).thenRun postI ?_
  intro high h eq preStop keep hv
  have saved := keep.cell ii.prior (slot.writeSize lv.fits)
  have last := dom.advance top
  obtain ⟨sb,loStop,limit,postStop⟩ := last.counter (space.right top) ar preStop hv
  have fresh := last.fresh (v := stop) preStop.1 rfl loStop limit.bound
  have ne : sb ≠ ib := by
    rintro rfl
    exact fresh (.inr ⟨_,ii.prior.mono other.size,saved.bound⟩)
  have ids : LoopCells M s v i stop ib sb :=
    ⟨ii.enlarge first.size (other.trans makeStop).size,
      jj.enlarge top.size (Nat.le_refl _),loI,loStop⟩
  apply Runs.of_exec
  refine exec_nullSeq (.done (limit.initComputed hv.val ?_))
  apply Runs.of_exec
  exact exec_nullSeq (.done (loop ib sb low high ids ⟨st,eq⟩ st _
    ⟨postStop,ne,saved.frame ne.symm,limit.writeSize hv.fits,rfl,hv.type,lv.fits,hv.fits⟩ _ _))

end LeanGen.VerifiedCCde.Preservation
