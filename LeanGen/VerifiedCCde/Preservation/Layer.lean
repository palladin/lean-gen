import LeanGen.VerifiedCCde.Preservation.Expression

/-! Lift a read-only expression through one unevaluated operand of a C node.
Sequenced nodes include the settled reads of the guard. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

variable {X : Ctx} {m m' : Mem} {r e t : RExpr} {Q R : RExpr → Prop}

theorem Move.impossible (h : Move X m e r m') (done : e.done.isSome) : False := by
  obtain ⟨_, _, plug, red⟩ := h
  cases e <;> simp [RExpr.done] at done
  all_goals cases plug; cases red

theorem Quiet.complete (h : Quiet X m e) (done : e.done.isSome) (post : Q e) :
    Settles X m Q e :=
  .done h done post

theorem Settles.advance (h : Quiet X m e) (active : e.done = none)
    (progress : ∃ t, Move X m e t m)
    (next : ∀ t m', Move X m e t m' → m' = m ∧ Settles X m Q t) :
    Settles X m Q e :=
  .step h active progress (fun t m' mv => (next t m' mv).1) (fun t mv => (next t m mv).2)

theorem Settles.source {a : Expr} (safe : Inert X.L X.act m (.src a))
    (red : Red X (.src a) m r m)
    (unique : ∀ t m', Red X (.src a) m t m' → t = r ∧ m' = m)
    (next : Settles X m Q r) : Settles X m Q (.src a) := by
  refine advance ⟨by simp [RExpr.touched, Reads], by intros; simp, ?_⟩ rfl ⟨_, _, _, .here, red⟩ ?_
  · intro _ _ _ plug; cases plug; exact safe
  · rintro t m' ⟨_, _, plug, step⟩
    cases plug
    obtain ⟨rfl, rfl⟩ := unique _ _ step
    exact ⟨rfl, next⟩

inductive Layer where
  | unary (n : ExprNode) (ty : QualType)
  | seqd (n : ExprNode) (ty : QualType) (fp : Footprint)

def Layer.around (l : Layer) (e : RExpr) : RExpr :=
  match l with
  | .unary n ty => .op n ty [e]
  | .seqd n ty fp => .seqd n ty fp e

def Layer.reads : Layer → Prop
  | .unary .. => True
  | .seqd _ _ fp => Reads fp

variable {l : Layer}

theorem Layer.active (l : Layer) (e : RExpr) : (l.around e).done = none := by cases l <;> rfl

theorem Layer.quiet (prior : l.reads) (outer : Inert X.L X.act m (l.around e))
    (inner : Quiet X m e) : Quiet X m (l.around e) := by
  cases l with
  | unary n ty =>
    refine ⟨?_, by intros; simp [around], ?_⟩
    · simpa [around, RExpr.touched, touchedList] using inner.reads
    · intro r x t plug
      cases plug with
      | here => exact outer
      | @kid _ _ _ i child _ _ _ atIndex hp =>
        cases i <;> simp at atIndex
        subst child
        exact inner.safe _ _ _ hp
  | seqd n ty fp =>
    refine ⟨?_, by intros; simp [around], ?_⟩
    · rw [around, RExpr.touched]; exact reads_append prior inner.reads
    · intro r x t plug
      cases plug with
      | here => exact outer
      | seqd hp => exact inner.safe _ _ _ hp

theorem Move.layer (l : Layer) (h : Move X m e r m') :
    Move X m (l.around e) (l.around r) m' := by
  obtain ⟨p, y, plug, red⟩ := h
  cases l with
  | unary => exact ⟨p, y, .kid (i := 0) rfl plug, red⟩
  | seqd => exact ⟨p, y, .seqd plug, red⟩

theorem Move.unlayer (h : Move X m (l.around e) t m') :
    Red X (l.around e) m t m' ∨ ∃ r, Move X m e r m' ∧ t = l.around r := by
  obtain ⟨p, y, plug, red⟩ := h
  cases l with
  | unary n ty =>
    cases plug with
    | here => exact .inl red
    | @kid _ _ _ i child _ _ _ atIndex hp =>
      cases i <;> simp at atIndex
      subst child
      exact .inr ⟨_, ⟨p, y, hp, red⟩, rfl⟩
  | seqd n ty fp =>
    cases plug with
    | here => exact .inl red
    | seqd hp => exact .inr ⟨_, ⟨p, y, hp, red⟩, rfl⟩

theorem Settles.layer (h : Settles X m Q e) (prior : l.reads)
    (inert : ∀ r, r.done = none → Inert X.L X.act m (l.around r))
    (wait : ∀ r t m', Quiet X m r → Red X (l.around r) m t m' → r.done.isSome)
    (finish : ∀ r, Quiet X m r → r.done.isSome → Q r → Settles X m R (l.around r)) :
    Settles X m R (l.around e) := by
  induction h with
  | done quiet val post => exact finish _ quiet val post
  | step quiet active progress stable _ ih =>
    obtain ⟨r, move⟩ := progress
    refine advance (Layer.quiet prior (inert _ active) quiet) (l.active _)
      ⟨_, move.layer l⟩ ?_
    intro t m' step
    rcases step.unlayer with outer | ⟨q, inner, rfl⟩
    · have h := wait _ _ _ quiet outer
      simp [active] at h
    · obtain rfl := stable _ _ inner
      exact ⟨rfl, ih q inner⟩

theorem Settles.applyLayer (h : Quiet X m e) (done : e.done.isSome) (prior : l.reads)
    (safe : Inert X.L X.act m (l.around e)) (red : Red X (l.around e) m r m)
    (next : ∀ t m', Red X (l.around e) m t m' → m' = m ∧ Settles X m Q t) :
    Settles X m Q (l.around e) := by
  refine advance (Layer.quiet prior safe h) (l.active _) ⟨_, _, _, .here, red⟩ ?_
  intro t m' step
  rcases step.unlayer with outer | ⟨q, inner, _⟩
  · exact next t m' outer
  · exact False.elim (inner.impossible done)

end LeanGen.VerifiedCCde.Preservation
