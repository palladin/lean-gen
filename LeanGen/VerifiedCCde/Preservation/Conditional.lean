import LeanGen.VerifiedCCde.Preservation.Layer

/-! The C conditional evaluates only the selected branch. A partial expression
in the other branch, including division by zero, cannot take a C step. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

variable {X : Ctx} {m : Mem} {p a b : Expr} {ty : QualType} {fp : Footprint}
    {r : RExpr} {v : Val}

theorem reads_settle (h : Reads fp) : Reads fp.settle := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  exact h s hs

/-- Eliminate unrelated expression-step rules for a scalar node. -/
scoped macro "scalar_inert" : tactic =>
  `(tactic| (
    refine {
      notBuiltin := rfl
      notCall := by intros; simp
      notVol := by intro _ _ _ _ h; cases h
      notVolRedex := by simp [VolRedex]
      notAtomic := by intro _ _ _ _ _ h; cases h
      notAtomicVol := by intro _ _ _ _ _ h; cases h
      notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
      notAtomicUBSome := by intro _ _ h; cases h
      notAgg := by intro n t kids eq; cases eq <;> simp [AggNodeIn] <;> grind
      notStmtExpr := by intros; simp
      notVolRMW := by intro _ _ _ _ _ _ h; cases h
      notVolRMWRedex := by simp [VolRMWRedex]
      notUB := ?_
      slice := ?_ }))

scoped macro "scalar_ub " proof:term : tactic =>
  `(tactic| (
    intro ub
    cases ub with
    | nullptrAccess hn => simp [NullptrRedex] at hn
    | bitField _ hb _ => cases hb
    | volObj ha | volAgg ha => simp [accessed] at ha
    | volBitField ha => simp [bfAccessed] at ha
    | volVa ha => simp [vaAccessed] at ha
    | picked _ hr => simp [RedReadsChar, readTarget] at hr
    | placed _ slice stuck =>
      simp [RedInSlice] at slice
      all_goals exact stuck ($proof _ (by first | exact slice | exact slice.1))))

theorem Settles.val (h : Reads fp) : Settles X m (isValue v) (.val v fp) := by
  refine .done ⟨by simpa [RExpr.touched] using h, by intros; simp, ?_⟩ rfl ⟨_, rfl⟩
  intro _ _ _ plug
  cases plug
  scalar_inert
  · scalar_ub id
  · simp [RedInSlice]

theorem sequenced_inert (n : ExprNode)
    (step : ∀ mem, r.done.isSome → ∃ t m', Red X (.seqd n ty fp r) mem t m') :
    Inert X.L X.act m (.seqd n ty fp r) := by
  scalar_inert
  · scalar_ub step
  · exact step m

private theorem cond_inert
    (step : ∀ mem, r.done.isSome → ∃ t m', Red X (.op (.cond p a b) ty [r]) mem t m') :
    Inert X.L X.act m (.op (.cond p a b) ty [r]) := by
  scalar_inert
  · scalar_ub step
  · exact fun ready => step _ (ready.1 r (by simp))

private theorem cond_source (cat : ValueCat) (pos : LeanCFrontend.SrcPos) :
    Inert X.L X.act m (.src (.mk (.cond p a b) ty cat pos)) := by
  scalar_inert
  · scalar_ub id
  · simp [RedInSlice]

private theorem cond_result (scalar : ¬ ArrIn (X.L.comps X.act.unit) ty.ty)
    (prior : Reads fp) (h : Settles X m (isValue v) r) :
    Settles X m (isValue v) (.seqd (.cond p a b) ty fp r) := by
  refine Settles.layer (l := .seqd (.cond p a b) ty fp) h prior ?_ ?_ ?_
  · intro r active
    exact sequenced_inert _ (fun _ ready => by simp [active] at ready)
  · intro r t m' h red
    change Red _ (.seqd (.cond p a b) ty fp r) _ _ _ at red
    cases red with
    | logR ex => simp at ex
    | valR => rfl
    | pendLiftSeqd => exact False.elim (h.noStore _ _ rfl)
  · rintro _ q done ⟨g, rfl⟩
    have read : Reads g := by simpa [RExpr.touched] using q.reads
    have step (mem : Mem) : Red X (.seqd (.cond p a b) ty fp (.val v g)) mem
        (.val v (fp ++ g ++ [])) mem :=
      .valR (.inl ⟨p, a, b, rfl⟩) (.inr ⟨scalar, rfl⟩)
    refine Settles.applyLayer (l := .seqd (.cond p a b) ty fp) q done prior
      (sequenced_inert _ (fun m' _ => ⟨_, _, step m'⟩)) (step m) ?_
    intro t m' red
    change Red _ (.seqd (.cond p a b) ty fp (.val v g)) _ _ _ at red
    cases red with
    | logR ex => simp at ex
    | valR _ tmp =>
      rcases tmp with ⟨yes, _⟩ | ⟨_, rfl⟩
      · exact absurd yes scalar
      · exact ⟨rfl, .val (by simpa using reads_append prior read)⟩

theorem flag_truth (m : Mem) (c : Bool) : truth m (.int (flagValue c)) = some c := by
  cases c <;> rfl

theorem Settles.cond {c : Bool} (scalar : ¬ ArrIn (X.L.comps X.act.unit) a.ty.ty)
    (test : Settles X m (isValue (.int (flagValue c))) (.src p))
    (chosen : Settles X m (isValue v) (.src (if c then a else b))) :
    Settles X m (isValue v) (.src (conditional p a b)) := by
  unfold conditional value
  refine source (cond_source ..) (Red.unfold (es := [p]) rfl) ?_ ?_
  · intro t m' red
    cases red with
    | vmUnfold kids => simp [vmKids] at kids
    | unfold kids => simp [kidsOf] at kids; subst_vars; exact ⟨rfl, rfl⟩
  refine Settles.layer (l := .unary (.cond p a b) a.ty) test trivial ?_ ?_ ?_
  · intro r active
    exact cond_inert (fun _ ready => by simp [active] at ready)
  · intro r t m' _ red
    change Red _ (.op (.cond p a b) a.ty [r]) _ _ _ at red
    cases red with
    | condL => rfl
    | defer lhs => simp [storeLhs] at lhs
    | pendLift through => contradiction
  · rintro _ q done ⟨g, rfl⟩
    have read : Reads g := by simpa [RExpr.touched] using q.reads
    have step (mem : Mem) : Red X (.op (.cond p a b) a.ty [.val (.int (flagValue c)) g]) mem
        (.seqd (.cond p a b) a.ty g.settle (.src (if c then a else b))) mem :=
      .condL (flag_truth mem c)
    refine Settles.applyLayer (l := .unary (.cond p a b) a.ty) q done trivial
      (cond_inert (fun m' _ => ⟨_, _, step m'⟩)) (step m) ?_
    intro t m' red
    change Red _ (.op (.cond p a b) a.ty [.val (.int (flagValue c)) g]) _ _ _ at red
    cases red with
    | condL truth =>
      rw [flag_truth] at truth
      cases truth
      exact ⟨rfl, cond_result scalar (reads_settle read) chosen⟩
    | pendLift through => contradiction

end LeanGen.VerifiedCCde.Preservation
