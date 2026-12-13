import LeanGen.Semantics

/-! A scalar array reduction can use a different scalar type for its accumulator. -/

set_option autoImplicit false

namespace LeanGen.Semantics

private abbrev Acc (k : Cde.Scalar) := Cde.Region.local (.scalar k) .empty

/-- Discharge one element update to prove the whole array reduction. -/
theorem withAccumulator_forArray_eq_foldl {k r : Cde.Scalar} (xs : List k.denote) (initial : r.denote)
    (update : r.denote → k.denote → r.denote)
    (step : backend.Local (Acc r) (.scalar r) → backend.Exp (Acc r) (.scalar k) →
      backend.Stm (Acc r) .unit)
    (hstep : ∀ a x, step (localOf Cde.Location.fst) (fun _ => .ok x) (a, ()) =
      .ok ((), (update a x, ()))) :
    ((backend.withAccumulator (σ := .empty) (t := .scalar r) (fun _ => .ok initial) fun sum =>
      backend.forArray (array (t := .scalar k) xs.toArray) (step sum))
      |> execute) = .ok (xs |>.foldl update initial) := by
  let updateState := fun (s : (Acc r).denote) x => (update s.1 x, s.2)
  have loop := forArray_eq_foldl (Γ := Acc r) (t := .scalar k) (xs |>.toArray)
    (step (localOf Cde.Location.fst)) updateState
    (by intro x s; exact hstep s.1 x) (initial, ())
  have hfold := List.foldl_hom (fun a : r.denote => (a, ())) (g₁ := update)
    (g₂ := updateState) (l := xs) (init := initial) (by intros; rfl)
  unfold execute
  rw [withAccumulator_eq_ok (Γ := .empty) (t := .scalar r) initial _ () () _ (by
    simpa only [List.foldl_toArray, hfold] using loop)]
  rfl

end LeanGen.Semantics
