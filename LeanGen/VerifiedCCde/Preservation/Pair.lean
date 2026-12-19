import LeanGen.VerifiedCCde.Preservation.Layer

/-! C may interleave operand steps. A pair of read-only evaluations terminates
with the same values under every permitted interleaving. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

variable {X : Ctx} {m m' : Mem} {a b t r : RExpr} {n : ExprNode} {ty : QualType}
    {P Q R : RExpr → Prop}

theorem Quiet.pair (left : Quiet X m a) (right : Quiet X m b)
    (root : Inert X.L X.act m (.op n ty [a, b])) :
    Quiet X m (.op n ty [a, b]) := by
  refine ⟨?_, by intros; simp, ?_⟩
  · rw [RExpr.touched, touchedList, touchedList, touchedList, List.append_nil]
    exact reads_append left.reads right.reads
  · intro r x t hp
    cases hp with
    | here => exact root
    | @kid _ _ _ i child _ _ _ atIndex plug =>
      match i, atIndex with
      | 0, h => simp at h; subst child; exact left.safe _ _ _ plug
      | 1, h => simp at h; subst child; exact right.safe _ _ _ plug

theorem Quiet.notPending {i : Nat} {st : PendStore}
    (left : Quiet X m a) (right : Quiet X m b)
    (h : [a, b][i]? = some (.pend st r)) : False := by
  match i, h with
  | 0, h => simp at h; exact left.noStore _ _ h
  | 1, h => simp at h; exact right.noStore _ _ h

theorem Move.first (h : Move X m a r m') :
    Move X m (.op n ty [a, b]) (.op n ty [r, b]) m' := by
  obtain ⟨p, y, hp, red⟩ := h
  exact ⟨p, y, .kid (i := 0) rfl hp, red⟩

theorem Move.second (h : Move X m b r m') :
    Move X m (.op n ty [a, b]) (.op n ty [a, r]) m' := by
  obtain ⟨p, y, hp, red⟩ := h
  exact ⟨p, y, .kid (i := 1) rfl hp, red⟩

theorem Move.unpair (h : Move X m (.op n ty [a, b]) t m') :
    Red X (.op n ty [a, b]) m t m' ∨
    (∃ r, Move X m a r m' ∧ t = .op n ty [r, b]) ∨
    (∃ r, Move X m b r m' ∧ t = .op n ty [a, r]) := by
  obtain ⟨p, y, hp, red⟩ := h
  cases hp with
  | here => exact .inl red
  | @kid _ _ _ i child _ _ _ atIndex plug =>
    match i, atIndex with
    | 0, h => simp at h; subst child; exact .inr (.inl ⟨_, ⟨p, y, plug, red⟩, rfl⟩)
    | 1, h => simp at h; subst child; exact .inr (.inr ⟨_, ⟨p, y, plug, red⟩, rfl⟩)

theorem Settles.applyPair (left : Quiet X m a) (right : Quiet X m b)
    (da : a.done.isSome) (db : b.done.isSome)
    (root : Inert X.L X.act m (.op n ty [a, b])) (red : Red X (.op n ty [a, b]) m r m)
    (next : ∀ t m', Red X (.op n ty [a, b]) m t m' → m' = m ∧ Settles X m R t) :
    Settles X m R (.op n ty [a, b]) := by
  refine advance (left.pair right root) rfl ⟨_, _, _, .here, red⟩ ?_
  intro t m' step
  rcases step.unpair with root | ⟨_, mv, _⟩ | ⟨_, mv, _⟩
  · exact next t m' root
  · exact (mv.impossible da).elim
  · exact (mv.impossible db).elim

/-- Induction over both evaluations. The motive may remember a property of
the left operand, for example that it is the designator of a named cell. -/
theorem Settles.bothInduction (W : RExpr → RExpr → Prop)
    (left : Settles X m P a) (right : Settles X m Q b)
    (finish : ∀ x y, Quiet X m x → Quiet X m y → x.done.isSome → y.done.isSome →
      P x → Q y → W x y)
    (step : ∀ x y, Quiet X m x → Quiet X m y → (x.done = none ∨ y.done = none) →
      ((∃ t, Move X m x t m) ∨ ∃ t, Move X m y t m) →
      (∀ r m', Move X m x r m' → m' = m ∧ W r y) →
      (∀ r m', Move X m y r m' → m' = m ∧ W x r) → W x y) : W a b := by
  induction left generalizing b with
  | done qa da pa =>
    induction right with
    | done qb db pb => exact finish _ _ qa qb da db pa pb
    | step qb db prog stable _ ih =>
      refine step _ _ qa qb (.inr db) (.inr prog) (fun _ _ h => (h.impossible da).elim) ?_
      intro r m' mv
      obtain rfl := stable _ _ mv
      exact ⟨rfl, ih r mv⟩
  | step qa da prog stable _ ih =>
    induction right with
    | done qb db pb =>
      refine step _ _ qa qb (.inl da) (.inl prog) ?_ (fun _ _ h => (h.impossible db).elim)
      intro r m' mv
      obtain rfl := stable _ _ mv
      exact ⟨rfl, ih r mv (.done qb db pb)⟩
    | step qb db p keep follow next =>
      refine step _ _ qa qb (.inl da) (.inl prog) ?_ ?_
      · intro r m' mv
        obtain rfl := stable _ _ mv
        exact ⟨rfl, ih r mv (.step qb db p keep follow)⟩
      · intro r m' mv
        obtain rfl := keep _ _ mv
        exact ⟨rfl, next r mv⟩

theorem Settles.pairInduction (W : RExpr → Prop)
    (advance : ∀ {e}, Quiet X m e → e.done = none → (∃ t, Move X m e t m) →
      (∀ t m', Move X m e t m' → m' = m ∧ W t) → W e)
    (left : Settles X m P a) (right : Settles X m Q b)
    (inert : ∀ x y, x.done = none ∨ y.done = none → Inert X.L X.act m (.op n ty [x, y]))
    (wait : ∀ x y t m', Quiet X m x → Quiet X m y → Red X (.op n ty [x, y]) m t m' →
      x.done.isSome ∧ y.done.isSome)
    (finish : ∀ x y, Quiet X m x → Quiet X m y → x.done.isSome → y.done.isSome →
      P x → Q y → W (.op n ty [x, y])) :
    W (.op n ty [a, b]) := by
  refine bothInduction (fun x y => W (.op n ty [x, y])) left right finish ?_
  intro x y qx qy active progress nx ny
  refine advance (qx.pair qy (inert x y active)) rfl ?_ ?_
  · rcases progress with ⟨_, mv⟩ | ⟨_, mv⟩
    · exact ⟨_, mv.first⟩
    · exact ⟨_, mv.second⟩
  · intro t m' step
    rcases step.unpair with root | ⟨r, inner, rfl⟩ | ⟨r, inner, rfl⟩
    · obtain ⟨dx, dy⟩ := wait _ _ _ _ qx qy root
      rcases active with h | h <;> simp [h] at *
    · exact nx r m' inner
    · exact ny r m' inner

theorem Settles.pair (left : Settles X m P a) (right : Settles X m Q b)
    (inert : ∀ x y, x.done = none ∨ y.done = none → Inert X.L X.act m (.op n ty [x, y]))
    (wait : ∀ x y t m', Quiet X m x → Quiet X m y → Red X (.op n ty [x, y]) m t m' →
      x.done.isSome ∧ y.done.isSome)
    (finish : ∀ x y, Quiet X m x → Quiet X m y → x.done.isSome → y.done.isSome →
      P x → Q y → Settles X m R (.op n ty [x, y])) :
    Settles X m R (.op n ty [a, b]) := by
  exact pairInduction (Settles X m R) (fun h => advance h) left right inert wait finish

end LeanGen.VerifiedCCde.Preservation
