import LeanGen.VerifiedCCde.Preservation.ArrayRead
import LeanGen.VerifiedCCde.Preservation.WriteBytes

/-! Checked C field selection and decay of a fixed array object. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

variable {X : Ctx} {m : Mem} {a : Expr} {id i b off sz : Nat} {ty : QualType}
    {mb : Member} {r : RExpr} {fp : Footprint}

theorem InBounds.add (h : InBounds m b (off + sz)) :
    Mem.PtrAdd m (.blk b off) sz (.blk b (off + sz)) := by
  obtain ⟨blk, hb, live, obj, fit⟩ := h
  rw [show off + sz = ((off : Int) + sz).toNat by omega]
  exact .blk hb live obj (by omega) (by omega) (by omega)

theorem InBounds.smaller {j : Nat} (h : InBounds m b (off + sz)) (le : j ≤ sz) :
    InBounds m b (off + j) := by
  obtain ⟨blk, hb, live, obj, fit⟩ := h
  exact ⟨blk,hb,live,obj,by omega⟩

scoped macro "checked_lvalue " proof:term : tactic =>
  `(tactic| (
  scalar_inert
  · intro ub
    cases ub with
    | nullptrAccess hn => simp [NullptrRedex] at hn
    | bitField _ hb _ => cases hb
    | volObj ha | volAgg ha => simp [accessed] at ha
    | volBitField ha => simp [bfAccessed] at ha
    | volVa ha => simp [vaAccessed] at ha
    | picked _ hr => simp [RedReadsChar, readTarget] at hr
    | placed more slice stuck => exact stuck ($proof _ more (slice.1 _ (by simp)))
    | _ => simp_all
  · exact fun ready => $proof _ .refl (ready.1 _ (by simp))))

private theorem member_inert (cat : a.cat = .lvalue)
    (step : ∀ mem, Mem.RevealMore m mem → r.done.isSome →
      ∃ q m', Red X (.op (.member a id i) ty [r]) mem q m') :
    Inert X.L X.act m (.op (.member a id i) ty [r]) := by
  checked_lvalue step

private theorem member_step
    (field : memberOf (X.L.comps X.act.unit) id i = some mb)
    (size : compSize (X.L.comps X.act.unit) id = some sz)
    (fit : mb.offset ≤ sz) (within : InBounds m b (off + sz)) :
    Red X (.op (.member a id i) ty [.loc (.blk b off) fp]) m
      (.loc (.blk b (off + mb.offset)) fp) m := by
  have step := Red.member (X := X) (m := m) (e := a) (ty := ty) (fp := fp)
    (p := .blk b off) field size within.add fit (within.smaller fit).add
  simpa [Mem.commitAdd, Mem.commit] using step

theorem Settles.member (place : Settles X m (isLocation (.blk b off)) (.src a))
    (cat : a.cat = .lvalue)
    (field : memberOf (X.L.comps X.act.unit) id i = some mb)
    (size : compSize (X.L.comps X.act.unit) id = some sz)
    (fit : mb.offset ≤ sz) (within : InBounds m b (off + sz)) :
    Settles X m (isLocation (.blk b (off + mb.offset))) (.src (lval mb.type (.member a id i))) := by
  refine source (inert_src (by intros; simp [lval])) (Red.unfold (es := [a]) rfl) ?_ ?_
  · intro t m' red
    unfold lval at red
    cases red with
    | vmUnfold kids => simp [vmKids] at kids
    | unfold kids => simp [kidsOf] at kids; subst_vars; exact ⟨rfl, rfl⟩
  refine layer (l := .unary (.member a id i) mb.type) place trivial ?_ ?_ ?_
  · intro r active
    exact member_inert cat (fun _ _ ready => by simp [active] at ready)
  · intro r t m' q red
    change Red _ (.op (.member a id i) _ [r]) _ _ _ at red
    cases red <;> try rfl
    case pendLift _ inside => exact (q.noStore _ _ (getElem_singleton_pend inside)).elim
  · rintro _ q done ⟨g, rfl⟩
    have read : Reads g := by simpa [RExpr.touched] using q.reads
    refine applyLayer (l := .unary (.member a id i) mb.type) q done trivial
      (member_inert cat (fun mem more _ => ⟨_,_, member_step field size fit (within.reveal more)⟩))
      (member_step field size fit within) ?_
    intro t m' red
    change Red _ (.op (.member a id i) _ [.loc (.blk b off) g]) _ _ _ at red
    cases red with
    | member get _ _ _ add =>
      rw [field] at get
      cases get
      simp only [Mem.norm] at add
      cases add
      rw [← Int.natCast_add, Int.toNat_natCast]
      exact ⟨by simp [Mem.commitAdd, Mem.commit], .loc read⟩
    | defer lhs => simp [storeLhs] at lhs
    | pendLift _ inside => cases getElem_singleton_pend inside

private theorem decay_inert
    (step : ∀ mem, Mem.RevealMore m mem → r.done.isSome →
      ∃ q m', Red X (.op (.conv .arrayDecay a false false) ty [r]) mem q m') :
    Inert X.L X.act m (.op (.conv .arrayDecay a false false) ty [r]) := by
  checked_lvalue step

theorem Settles.decay {al : Nat} (place : Settles X m (isLocation (.blk b off)) (.src a))
    (extent : ∀ mem, decayExtent X.L X.act mem a = (sz,al))
    (within : ObjectAt m b off sz al (fun _ => True)) :
    Settles X m (isValue (.ptr (.blk b off))) (.src (value ty (.conv .arrayDecay a false false))) := by
  refine source (inert_src (by intros; simp [value])) (Red.unfold (es := [a]) rfl) ?_ ?_
  · intro t m' red
    unfold value at red
    cases red with
    | vmUnfold kids => simp [vmKids] at kids
    | unfold kids => simp [kidsOf] at kids; subst_vars; exact ⟨rfl,rfl⟩
  refine layer (l := .unary (.conv .arrayDecay a false false) ty) place trivial ?_ ?_ ?_
  · intro r active
    exact decay_inert (fun _ _ ready => by simp [active] at ready)
  · intro r t m' q red
    change Red _ (.op (.conv .arrayDecay a false false) _ [r]) _ _ _ at red
    cases red <;> try rfl
    case pendLift _ inside => exact (q.noStore _ _ (getElem_singleton_pend inside)).elim
    all_goals simp_all [storeLhs]
  · rintro _ q done ⟨g, rfl⟩
    have read : Reads g := by simpa [RExpr.touched] using q.reads
    have object : Writable m b off (.int sz false) al := within
    refine applyLayer (l := .unary (.conv .arrayDecay a false false) ty) q done trivial
      (decay_inert (fun mem more _ => ⟨_,_, .arrayDecay (extent mem)
        (ObjectAt.resolve (object.revealMore more))⟩))
      (.arrayDecay (extent m) within.resolve) ?_
    intro t m' red
    change Red _ (.op (.conv .arrayDecay a false false) _ [.loc (.blk b off) g]) _ _ _ at red
    cases red with
    | arrayDecay => exact ⟨rfl, .val read⟩
    | defer lhs => simp [storeLhs] at lhs
    | pendLift _ inside => cases getElem_singleton_pend inside

end LeanGen.VerifiedCCde.Preservation
