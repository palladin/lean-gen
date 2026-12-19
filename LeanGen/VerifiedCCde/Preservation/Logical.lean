import LeanGen.VerifiedCCde.Preservation.Conditional

/-! Short-circuit expressions in the division and dimension guards. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

variable {X : Ctx} {m : Mem} {r : RExpr} {a b : Expr} {x y : Bool} {fp : Footprint}

def logical (disj : Bool) (a b : Expr) : ExprNode :=
  if disj then .logOr a b else .logAnd a b

private theorem logical_inert (d : Bool)
    (step : ∀ mem, r.done.isSome → ∃ t m', Red X (.op (logical d a b) flag [r]) mem t m') :
    Inert X.L X.act m (.op (logical d a b) flag [r]) := by
  cases d <;> simp only [logical, Bool.false_eq_true, ↓reduceIte] at * <;> scalar_inert
  all_goals first | scalar_ub step | exact fun ready => step _ (ready.1 r (by simp))

private theorem logical_source (d : Bool) (a b : Expr) :
    Inert X.L X.act m (.src (value flag (logical d a b))) := by
  cases d <;> simp only [value, logical, Bool.false_eq_true, ↓reduceIte] <;> scalar_inert
  all_goals first | scalar_ub id | simp [RedInSlice]

private theorem logical_result (d : Bool) (prior : Reads fp)
    (h : Settles X m (isValue (.int (flagValue y))) (.src b)) :
    Settles X m (isValue (.int (flagValue y))) (.seqd (logical d a b) flag fp (.src b)) := by
  let n := logical d a b
  have shape : (∃ i j, n = .logAnd i j) ∨ ∃ i j, n = .logOr i j := by
    cases d <;> simp [n, logical]
  refine Settles.layer (l := .seqd n flag fp) h prior ?_ ?_ ?_
  · intro r active
    exact sequenced_inert _ (fun _ ready => by simp [active] at ready)
  · intro r t m' h red
    change Red _ (.seqd n flag fp r) _ _ _ at red
    cases d <;> simp only [n, logical, Bool.false_eq_true, ↓reduceIte] at red <;> cases red
    all_goals first | rfl | exact False.elim (h.noStore _ _ rfl)
  · rintro _ q done ⟨g, rfl⟩
    have read : Reads g := by simpa [RExpr.touched] using q.reads
    have step (mem : Mem) : Red X (.seqd n flag fp (.val (.int (flagValue y)) g)) mem
        (.val (.int (flagValue y)) (fp ++ g)) mem :=
      .logR shape (flag_truth mem y)
    refine Settles.applyLayer (l := .seqd n flag fp) q done prior
      (sequenced_inert _ (fun m' _ => ⟨_, _, step m'⟩)) (step m) ?_
    intro t m' red
    change Red _ (.seqd n flag fp (.val (.int (flagValue y)) g)) _ _ _ at red
    cases d <;> simp only [n, logical, Bool.false_eq_true, ↓reduceIte] at red <;> cases red
    all_goals first
      | (rename_i tv; rw [flag_truth] at tv; cases tv; exact ⟨rfl, .val (reads_append prior read)⟩)
      | (rename_i ex _; simp at ex)

private def rest (d x : Bool) (a b : Expr) (fp : Footprint) : RExpr :=
  if x = d then .val (.int (flagValue d)) fp.settle
  else .seqd (logical d a b) flag fp.settle (.src b)

private theorem logical_step (d x : Bool) (a b : Expr) (fp : Footprint) (m : Mem) :
    Red X (.op (logical d a b) flag [.val (.int (flagValue x)) fp]) m (rest d x a b fp) m := by
  cases d <;> cases x
  · exact .logAndL (flag_truth m false)
  · exact .logAndL (flag_truth m true)
  · exact .logOrL (flag_truth m false)
  · exact .logOrL (flag_truth m true)

theorem Settles.logicalGuard (d : Bool)
    (left : Settles X m (isValue (.int (flagValue x))) (.src a))
    (right : x ≠ d → Settles X m (isValue (.int (flagValue y))) (.src b)) :
    Settles X m (isValue (.int (flagValue (if x = d then d else y))))
      (.src (value flag (logical d a b))) := by
  refine source (logical_source ..) (Red.unfold (es := [a]) (by cases d <;> rfl)) ?_ ?_
  · intro t m' red
    cases d <;> simp only [value, logical, Bool.false_eq_true, ↓reduceIte] at red <;> cases red
    all_goals rename_i kids; simp [vmKids, kidsOf] at kids
    all_goals subst_vars; exact ⟨rfl, rfl⟩
  refine layer (l := .unary (logical d a b) flag) left trivial ?_ ?_ ?_
  · intro r active
    exact logical_inert d (fun _ ready => by simp [active] at ready)
  · intro r t m' _ red
    change Red _ (.op (logical d a b) flag [r]) _ _ _ at red
    cases d <;> simp only [logical, Bool.false_eq_true, ↓reduceIte] at red <;> cases red
    all_goals first | rfl | contradiction | (rename_i lhs; simp [storeLhs] at lhs)
  · rintro _ q done ⟨g, rfl⟩
    have read : Reads g := by simpa [RExpr.touched] using q.reads
    have step := logical_step (X := X) d x a b g
    refine applyLayer (l := .unary (logical d a b) flag) q done trivial
      (logical_inert d (fun m' _ => ⟨_, _, step m'⟩)) (step m) ?_
    have next : Settles X m (isValue (.int (flagValue (if x = d then d else y)))) (rest d x a b g) := by
      unfold rest
      split
      · exact .val (reads_settle read)
      · exact logical_result d (reads_settle read) (right ‹_›)
    intro t m' red
    change Red _ (.op (logical d a b) flag [.val (.int (flagValue x)) g]) _ _ _ at red
    cases d <;> simp only [logical, Bool.false_eq_true, ↓reduceIte] at red <;> cases red
    all_goals first | contradiction | (rename_i tv; rw [flag_truth] at tv; cases tv; cases x <;> exact ⟨rfl, next⟩)

end LeanGen.VerifiedCCde.Preservation
