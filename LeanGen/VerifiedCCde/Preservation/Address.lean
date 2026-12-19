import LeanGen.VerifiedCCde.Preservation.Pair
import LeanGen.VerifiedCCde.Preservation.Conditional
import LeanGen.VerifiedCCde.Preservation.Memory

/-! Array addressing preserves the block identity and advances the byte offset
by the index times the C stride. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

variable {X : Ctx} {m m' : Mem} {a i : Expr} {sz b off j : Nat} {ty : QualType}
    {r t : RExpr} {fp : Footprint}

def InBounds (m : Mem) (b off : Nat) :=
  ∃ blk, m.blocks b = some blk ∧ blk.alive ∧ blk.isObject ∧ off ≤ blk.size

theorem InBounds.reveal (h : InBounds m b off) (more : Mem.RevealMore m m') :
    InBounds m' b off := by
  induction more with
  | refl => exact h
  | @step a d _ id addr reveal _ ih =>
    apply ih
    obtain ⟨blk, hb, rest⟩ := h
    cases reveal with
    | known => exact ⟨_, hb, rest⟩
    | fresh bind =>
      by_cases eq : b = id
      · subst id
        rw [hb] at bind; cases bind
        exact ⟨{blk with addr := some addr}, by simp [Mem.update], rest⟩
      · exact ⟨blk, by simp [Mem.update, eq, hb], rest⟩

private theorem add_inert
    (step : ∀ mem, Mem.RevealMore m mem → r.done.isSome → t.done.isSome →
      ∃ q m', Red X (.op (.ptrAdd a i sz false) ty [r,t]) mem q m') :
    Inert X.L X.act m (.op (.ptrAdd a i sz false) ty [r,t]) := by
  scalar_inert
  · intro ub
    cases ub with
    | nullptrAccess hn => simp [NullptrRedex] at hn
    | earlyRead h | earlyVolObj h => simp [compoundLhs] at h
    | bitField _ hb _ => cases hb
    | volObj ha | volAgg ha => simp [accessed] at ha
    | volBitField ha => simp [bfAccessed] at ha
    | volVa ha => simp [vaAccessed] at ha
    | picked _ hr => simp [RedReadsChar, readTarget] at hr
    | placed more slice stuck => exact stuck (step _ more (slice.1 _ (by simp)) (slice.1 _ (by simp)))
  · exact fun ready => step _ .refl (ready.1 r (by simp)) (ready.1 t (by simp))

private theorem ptr_step {g : Footprint} (within : InBounds m b (off + j * sz))
    (ok : NoConflict [fp, g]) :
    Red X (.op (.ptrAdd a i sz false) ty [.val (.ptr (.blk b off)) fp, .val (.int j) g]) m
      (.val (.ptr (.blk b (off + j * sz))) (fp ++ g)) m := by
  obtain ⟨blk, hb, live, obj, fit⟩ := within
  have add : Mem.PtrAdd m (.blk b off) ((j : Int) * sz) (.blk b (off + j * sz)) := by
    have eq : off + j * sz = ((off : Int) + (j : Int) * sz).toNat := by
      rw [← Int.natCast_mul, ← Int.natCast_add, Int.toNat_natCast]
    rw [eq]
    exact .blk hb live obj (by omega) (by exact_mod_cast Nat.zero_le _) (by exact_mod_cast fit)
  have step := Red.ptrAdd (X := X) (m := m) (a := a) (i := i) (ty := ty) (sz := sz)
    (p := .blk b off) (n := j) (sub := false) ok add
  simpa [Mem.commitAdd, Mem.commit] using step

theorem Settles.ptrAdd (left : Settles X m (isValue (.ptr (.blk b off))) (.src a))
    (right : Settles X m (isValue (.int j)) (.src i))
    (within : InBounds m b (off + j * sz)) :
    Settles X m (isValue (.ptr (.blk b (off + j * sz)))) (.src (value ty (.ptrAdd a i sz false))) := by
  refine source (inert_src (by intros; simp [value])) (Red.unfold (es := [a,i]) rfl) ?_ ?_
  · intro t m' red
    unfold value at red
    cases red with
    | vmUnfold kids => simp [vmKids] at kids
    | unfold kids => simp [kidsOf] at kids; subst_vars; exact ⟨rfl, rfl⟩
  refine pair left right ?_ ?_ ?_
  · intro r t active
    apply add_inert
    intro mem more dr dt
    rcases active with eq | eq <;> simp [eq] at *
  · intro r t q m' l h red
    cases red <;> try exact ⟨rfl, rfl⟩
    case pendLift _ inside => exact (l.notPending h inside).elim
    all_goals simp_all [storeLhs, compoundLhs]
  · rintro _ _ qa qb da db ⟨f, rfl⟩ ⟨g, rfl⟩
    have fa : Reads f := by simpa [RExpr.touched] using qa.reads
    have fb : Reads g := by simpa [RExpr.touched] using qb.reads
    have ok : NoConflict [f,g] := noConflict_reads (by simp [fa, fb])
    refine applyPair qa qb da db (add_inert (fun mem more _ _ => ⟨_, _, ptr_step (within.reveal more) ok⟩))
      (ptr_step within ok) ?_
    intro r mem red
    cases red with
    | ptrAdd _ add =>
      simp only [Mem.norm, Bool.false_eq_true, ↓reduceIte] at add
      cases add
      refine ⟨by simp [Mem.commitAdd, Mem.commit], ?_⟩
      rw [← Int.natCast_mul, ← Int.natCast_add, Int.toNat_natCast]
      exact .val (reads_append fa fb)
    | pendLift _ hp => have := List.mem_of_getElem? hp; simp at this
    | vmStride => simp_all [vmStride]

theorem Settles.loc {p : Ptr} (h : Reads fp) :
    Settles X m (isLocation p) (.loc p fp) := by
  refine .done ⟨by simpa [RExpr.touched] using h, by intros; simp, ?_⟩ rfl ⟨_, rfl⟩
  intro _ _ _ plug
  cases plug
  scalar_inert
  · scalar_ub id
  · simp [RedInSlice]

private theorem deref_inert
    (step : ∀ mem, r.done.isSome → ∃ q m', Red X (.op (.deref a false) ty [r]) mem q m') :
    Inert X.L X.act m (.op (.deref a false) ty [r]) := by
  scalar_inert
  · scalar_ub step
  · exact fun ready => step _ (ready.1 r (by simp))

theorem Settles.deref {p : Ptr} (ty : QualType)
    (pointer : Settles X m (isValue (.ptr p)) (.src a)) :
    Settles X m (isLocation p) (.src (lval ty (.deref a false))) := by
  refine source (inert_src (by intros; simp [lval])) (Red.unfold (es := [a]) rfl) ?_ ?_
  · intro t m' red
    unfold lval at red
    cases red with
    | vmUnfold kids => simp [vmKids] at kids
    | unfold kids => simp [kidsOf] at kids; subst_vars; exact ⟨rfl, rfl⟩
  refine layer (l := .unary (.deref a false) ty) pointer trivial ?_ ?_ ?_
  · intro r active
    exact deref_inert (fun _ ready => by simp [active] at ready)
  · intro r t m' q red
    change Red _ (.op (.deref a false) ty [r]) _ _ _ at red
    cases red with
    | deref => rfl
    | defer lhs => simp [storeLhs] at lhs
    | pendLift _ inside => exact (q.noStore _ _ (getElem_singleton_pend inside)).elim
  · rintro _ q done ⟨g, rfl⟩
    have read : Reads g := by simpa [RExpr.touched] using q.reads
    refine applyLayer (l := .unary (.deref a false) ty) q done trivial
      (deref_inert (fun _ _ => ⟨_, _, .deref⟩)) .deref ?_
    intro t m' red
    change Red _ (.op (.deref a false) ty [.val (.ptr p) g]) _ _ _ at red
    cases red with
    | deref => exact ⟨rfl, .loc read⟩
    | pendLift _ inside => cases getElem_singleton_pend inside

private theorem address_inert
    (step : ∀ mem, r.done.isSome → ∃ q m', Red X (.op (.addrOf a) ty [r]) mem q m') :
    Inert X.L X.act m (.op (.addrOf a) ty [r]) := by
  scalar_inert
  · scalar_ub step
  · exact fun ready => step _ (ready.1 r (by simp))

theorem Settles.address {p : Ptr} (place : Settles X m (isLocation p) (.src a)) :
    Settles X m (isValue (.ptr p)) (.src (VerifiedCCde.address a)) := by
  refine source (inert_src (by intros; simp [VerifiedCCde.address, value])) (Red.unfold (es := [a]) rfl) ?_ ?_
  · intro t m' red
    unfold VerifiedCCde.address value at red
    cases red with
    | vmUnfold kids => simp [vmKids] at kids
    | unfold kids => simp [kidsOf] at kids; subst_vars; exact ⟨rfl, rfl⟩
  refine layer (l := .unary (.addrOf a) (ptr a.ty)) place trivial ?_ ?_ ?_
  · intro r active
    exact address_inert (fun _ ready => by simp [active] at ready)
  · intro r t m' q red
    change Red _ (.op (.addrOf a) _ [r]) _ _ _ at red
    cases red with
    | addrOf => rfl
    | defer lhs => simp [storeLhs] at lhs
    | pendLift _ inside => exact (q.noStore _ _ (getElem_singleton_pend inside)).elim
  · rintro _ q done ⟨g, rfl⟩
    have read : Reads g := by simpa [RExpr.touched] using q.reads
    refine applyLayer (l := .unary (.addrOf a) (ptr a.ty)) q done trivial
      (address_inert (fun _ _ => ⟨_, _, .addrOf⟩)) .addrOf ?_
    intro t m' red
    change Red _ (.op (.addrOf a) _ [.loc p g]) _ _ _ at red
    cases red with
    | addrOf => exact ⟨rfl, .val read⟩
    | defer lhs => simp [storeLhs] at lhs
    | pendLift _ inside => cases getElem_singleton_pend inside

end LeanGen.VerifiedCCde.Preservation
