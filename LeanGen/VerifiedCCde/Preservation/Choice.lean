import LeanGen.VerifiedCCde.Preservation.BlockResult

/-! Short-circuit a pair of expression builders. Only the selected branch
executes a prelude, and earlier values (including the condition itself) remain
available when the residual conditional is evaluated. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Semantics (Fault)
variable {α : Type} {w : World} {base : Nat} {P : Assertion} {V : ValueRel α}
    {o s t u d m : Context} {p a b e : Expr} {x y : Build Expr}

def pick (v : LocalVar) (p a b : Expr) (d m : Context) :=
  Stmt.ite p (resultBlock (varExpr v) a d.block) (resultBlock (varExpr v) b m.block)

def chosen (s : Context) (v : LocalVar) (p a b : Expr) (d m : Context) :=
  let decl := declared (restored s m) v #[]
  { decl with block.statements := decl.block.statements.push (pick v p a b d m) }

theorem choose_ok (gen : choose p x y s = .ok (e,t)) :
    ∃ a b d m, x (inner s) = .ok (a,d) ∧ y (inner d) = .ok (b,m) ∧ a.ty = b.ty ∧ valueType a.ty = true ∧
      ((d.block.statements.isEmpty ∧ m.block.statements.isEmpty ∧
        e = conditional p a b ∧ t = restored s m) ∨
       ∃ al, alignment a.ty (restored s m) = .ok (al,restored s m) ∧
        let v := localVar m a.ty al false
        e = read (varExpr v) ∧ t = chosen s v p a b d m) := by
  unfold choose at gen
  obtain ⟨⟨a,_⟩,_,hx,rest⟩ := bind_ok gen
  obtain ⟨d,fx,rfl,rfl⟩ := capture_ok hx
  obtain ⟨⟨b,_⟩,_,hy,out⟩ := bind_ok rest
  obtain ⟨m,fy,rfl,rfl⟩ := capture_ok hy
  by_cases ok : (decide (a.ty = b.ty) && valueType a.ty) = true
  · simp only [ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at out
    obtain ⟨eq, data⟩ := Bool.and_eq_true_iff.mp ok
    refine ⟨a,b,d,m,fx,fy,of_decide_eq_true eq,data,?_⟩
    by_cases empty : (d.block.statements.isEmpty && m.block.statements.isEmpty) = true
    · simp only [empty,↓reduceIte] at out
      cases out
      exact .inl ⟨(Bool.and_eq_true_iff.mp empty).1,(Bool.and_eq_true_iff.mp empty).2,rfl,rfl⟩
    · simp only [empty] at out
      obtain ⟨_,_,hd,last⟩ := bind_ok out
      obtain ⟨al,ha,rfl,rfl⟩ := declare_ok hd
      cases last
      right
      exact ⟨al,ha,rfl,rfl⟩
  · have no := Bool.eq_false_iff.mpr ok
    simp only [no,Bool.not_false,↓reduceIte] at out
    cases out

theorem Extends.restored (l : Extends (inner s) d) (r : Extends (inner d) m) :
    Extends s (Preservation.restored s m) :=
  ⟨r.params.trans l.params,r.dimensions.trans l.dimensions,l.locals.trans r.locals,
    l.composites.trans r.composites,List.prefix_refl _,List.prefix_refl _,
    fun name h => r.uses name (l.uses name h),.same rfl,l.numbered.trans r.numbered r.locals⟩

theorem Extends.chosen (v : LocalVar) (p a b : Expr)
    (l : Extends (inner s) d) (r : Extends (inner d) m)
    (name : v.name = s!"v{m.locals.size}") (plain : PlainLocal v) :
    Extends s (Preservation.chosen s v p a b d m) :=
  ((l.restored r).trans (.declare _ v #[] name plain)).trans (Extends.emit (stmt := pick v p a b d m) rfl)

theorem Appends.chosen (s : Context) (v : LocalVar) (p a b : Expr) (d m : Context) :
    Appends s (Preservation.chosen s v p a b d m) [.init v.name #[], pick v p a b d m] := by
  simp [Appends, Preservation.chosen, declared, restored]

def Under (w : World) (base : Nat) (P : Assertion) (o : Context)
    (val : Except Fault α) (gen : Build Expr) (V : ValueRel α) :=
  ∀ Q : Assertion, (∀ f, Q f → P f) → Rule w base Q o val gen V

variable {test : Except Fault Bool} {l r : Except Fault α} {guard : Build Expr}

theorem Rule.choice (copy : Material w V) (cond : Rule w base P o test guard (Flag w))
    (yes : Under w base P o l x V) (no : Under w base P o r y V) :
    Rule w base P o (do if ← test then l else r) (do choose (← guard) x y) V := by
  intro s t e vis ok
  obtain ⟨pred,u,hp,last⟩ := bind_ok ok
  obtain ⟨a,b,d,m,first,second,ty,data,shape⟩ := choose_ok last
  obtain ⟨front,compute⟩ := cond vis hp
  have vu := (vis.advance front).inner
  obtain ⟨left,hl⟩ := yes P (fun _ h => h) vu first
  have vd := (vu.advance left).inner
  obtain ⟨right,hr⟩ := no P (fun _ h => h) vd second
  rcases shape with ⟨emptyL,emptyR,rfl,rfl⟩ | ⟨al,built,rfl,rfl⟩
  · have rest := left.restored right
    refine ⟨front.trans rest,fun supply => ?_⟩
    obtain ⟨resL,resR⟩ := (supply.right front).stock.pureBranches left right emptyL emptyR rfl
    refine (compute (supply.left rest)).bind rest.size (tailCode := []) ?_ ?_
    · simp [Appends,restored]
    intro c f pre p tail cont stk
    have stay : Keeps base u.locals.size f f := .refl ..
    cases c with
    | true =>
      have nilL : d.block.statements = (inner u).block.statements := by
        simpa [inner,Array.isEmpty_iff] using emptyL
      obtain ⟨v,eq,val⟩ := (hl resL).empty nilL pre
      simp only [eq,↓reduceIte]
      refine Runs.ok ⟨f,rfl,pre,stay,fun g keep => copy.cond ty (p g (keep.restrict rest.size)) ?_⟩
      exact val g (keep.restrict right.size)
    | false =>
      have nilR : m.block.statements = (inner d).block.statements := by
        simpa [inner,Array.isEmpty_iff] using emptyR
      obtain ⟨v,eq,val⟩ := (hr resR).empty nilR pre
      simp only [eq,Bool.false_eq_true,↓reduceIte]
      refine Runs.ok ⟨f,rfl,pre,stay,fun g keep => copy.cond ty (p g (keep.restrict rest.size)) ?_⟩
      exact val g keep
  · let v := localVar m a.ty al false
    have rest := Extends.chosen v pred a b left right rfl (PlainLocal.of_alignment data built)
    refine ⟨front.trans rest,fun supply => ?_⟩
    obtain ⟨slot,⟨L,enter,ls⟩,R,leave,rs⟩ :=
      (supply.right front).stock.branches (v := v) left right rfl (PlainLocal.of_alignment data built) rfl rfl rfl
    refine (compute (supply.left rest)).bind rest.size (Appends.chosen ..) ?_
    intro c f pre p tail cont stk
    apply Runs.of_exec
    refine exec_nullSeq (.done (slot.reset pre ?_))
    intro g inv keep
    apply Runs.of_exec
    refine exec_nullSeq (.done ((p g keep).evaluates.ite ?_))
    have old : PriorName (chosen u v pred a b d m).locals.size v.name := by
      exact .inr ⟨m.locals.size,by simp [chosen,declared,restored],rfl⟩
    cases c with
    | true =>
      have sub := fun bs => (yes (L bs) (enter.parent bs) vu first).2 (ls bs)
      refine (enter.result sub (Nat.le_refl _) old slot rfl copy inv).mono ?_
      rintro x _ ⟨z,rfl,post,future,val⟩
      exact ⟨_,rfl,post,keep.trans future,val⟩
    | false =>
      have sub := fun bs => (no (R bs) (leave.parent bs) vd second).2 (rs bs)
      refine (leave.result sub left.size old slot ty copy inv).mono ?_
      rintro x _ ⟨z,rfl,post,future,val⟩
      exact ⟨_,rfl,post,keep.trans future,val⟩

end LeanGen.VerifiedCCde.Preservation
