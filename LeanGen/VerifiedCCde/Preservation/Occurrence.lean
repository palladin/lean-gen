import LeanGen.VerifiedCCde.Preservation.InitFrame

/-! Each initializer occurrence has its own source position. Changing that position preserves every first reduction. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Storage
variable {X : Ctx} {m m' : Mem} {r : RExpr} {Q : RExpr → Prop} {node : ExprNode}
    {ty : QualType} {cat : ValueCat} {a : Expr}

theorem reposition {old new} (red : Red X (.src (.mk node ty cat old)) m r m') :
    Red X (.src (.mk node ty cat new)) m r m' := by
  cases red with
  | localVar h => exact .localVar h
  | globalVar h => exact .globalVar h
  | intConst => exact .intConst
  | sizeofType => exact .sizeofType
  | alignofType => exact .alignofType
  | floatConst a b c => exact .floatConst a b c
  | unfold h => exact .unfold h
  | objectSize a b => exact .objectSize a b
  | complexConst a b c => exact .complexConst a b c
  | litStart a b c d e => exact .litStart a b c d e
  | litStartAgg a b c d e f g h i j k l => exact .litStartAgg a b c d e f g h i j k l
  | stringLit h => exact .stringLit h
  | vmUnfold h => exact .vmUnfold h
  | allocaUnfold a b => exact .allocaUnfold a b

theorem Move.reposition {old new} (h : Move X m (.src (.mk node ty cat old)) r m') :
    Move X m (.src (.mk node ty cat new)) r m' := by
  obtain ⟨_,_,plug,red⟩ := h
  cases plug
  exact ⟨_,_,.here,Preservation.reposition red⟩

theorem Settles.occurrence (h : Settles X m Q (.src a)) (i : Nat) :
    Settles X m Q (.src (Storage.occurrence i a)) := by
  cases a with | mk n t c old =>
  cases h with
  | done _ done => cases done
  | step quiet _ progress stable next =>
    obtain ⟨_,step⟩ := progress
    refine .step ⟨by simp [RExpr.touched,Reads],by intros; simp,?_⟩ rfl
      ⟨_,step.reposition⟩ (fun _ _ h => stable _ _ h.reposition) (fun _ h => next _ h.reposition)
    intro _ _ _ plug
    cases plug
    apply inert_src
    intro xs body v ty cat loc eq
    cases eq
    exact (quiet.safe _ (.val .void []) _ .here).notStmtExpr _ _ _ _ _ old rfl

end LeanGen.VerifiedCCde.Preservation
