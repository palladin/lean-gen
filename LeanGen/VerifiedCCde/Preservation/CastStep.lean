import LeanGen.VerifiedCCde.Preservation.Conditional

/-! C integer conversions over arbitrary terminating read-only expressions. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

variable {X : Ctx} {m : Mem} {a : Expr} {i j : LeanCFrontend.IntKind} {r : RExpr} {z : Int}

private theorem cast_inert (ta : a.ty.ty = .int i)
    (step : ∀ mem, r.done.isSome →
      ∃ t m', Red X (.op (.conv .cast a true false) (qual (.int j)) [r]) mem t m') :
    Inert X.L X.act m (.op (.conv .cast a true false) (qual (.int j)) [r]) := by
  scalar_inert
  · intro ub
    cases ub with
    | nullptrAccess hn => simp [NullptrRedex] at hn
    | bitField _ hb _ => cases hb
    | volObj ha | volAgg ha => simp [accessed] at ha
    | volBitField ha => simp [bfAccessed] at ha
    | volVa ha => simp [vaAccessed] at ha
    | picked _ hr => simp [RedReadsChar, readTarget] at hr
    | enumFlt _ he => simp [enumFltConvTys, ta, qual] at he
    | placed _ slice stuck => exact stuck (step _ (slice.1 _ (by simp)))
  · exact fun ready => step _ (ready.1 r (by simp))

private theorem cast_source (a : Expr) (j : LeanCFrontend.IntKind) :
    Inert X.L X.act m (.src (value (qual (.int j)) (.conv .cast a true false))) := by
  unfold value
  scalar_inert
  · scalar_ub id
  · simp [RedInSlice]

theorem Settles.castInt (ta : a.ty.ty = .int i) (j : LeanCFrontend.IntKind)
    (h : Settles X m (isValue (.int z)) (.src a)) :
    Settles X m (isValue (.int (convInt X.L.target j z)))
      (.src (value (qual (.int j)) (.conv .cast a true false))) := by
  refine source (cast_source ..) (Red.unfold (es := [a]) rfl) ?_ ?_
  · intro t m' red
    unfold value at red
    cases red with
    | vmUnfold kids => simp [vmKids] at kids
    | unfold kids => simp [kidsOf] at kids; subst_vars; exact ⟨rfl, rfl⟩
  refine Settles.layer (l := .unary (.conv .cast a true false) (qual (.int j))) h trivial ?_ ?_ ?_
  · intro r active
    exact cast_inert ta (fun _ ready => by simp [active] at ready)
  · intro r t m' q red
    change Red _ (.op (.conv .cast a true false) (qual (.int j)) [r]) _ _ _ at red
    cases red with
    | conv | convEnumFlt | castAgg => rfl
    | defer lhs => simp [storeLhs] at lhs
    | pendLift through inside => exact (q.noStore _ _ (getElem_singleton_pend inside)).elim
  · rintro _ q done ⟨g, rfl⟩
    have read : Reads g := by simpa [RExpr.touched] using q.reads
    have step (mem : Mem) : Red X (.op (.conv .cast a true false) (qual (.int j)) [.val (.int z) g]) mem
        (.val (.int (convInt X.L.target j z)) g) mem :=
      .conv (.int (by simp) ta rfl)
    refine Settles.applyLayer (l := .unary (.conv .cast a true false) (qual (.int j))) q done trivial
      (cast_inert ta (fun m' _ => ⟨_, _, step m'⟩)) (step m) ?_
    intro t m' red
    change Red _ (.op (.conv .cast a true false) (qual (.int j)) [.val (.int z) g]) _ _ _ at red
    cases red with
    | conv hc =>
      cases hc <;> simp_all [qual, QualType.ty]
      exact .val read
    | convEnumFlt _ he => simp [enumFltConvTys, ta, qual] at he
    | pendLift _ inside => cases getElem_singleton_pend inside

end LeanGen.VerifiedCCde.Preservation
