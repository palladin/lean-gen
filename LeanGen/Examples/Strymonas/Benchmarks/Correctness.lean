import LeanGen.Semantics
import LeanGen.Examples.Strymonas.Benchmarks.Spec
import LeanGen.Examples.Strymonas.Benchmarks.Kernel

set_option autoImplicit false

namespace LeanGen.Examples.Strymonas.Benchmarks

open Semantics (backend)

private abbrev Acc := UInt32 × Unit

private def acc : Semantics.Location Acc UInt32 :=
  { get := Prod.fst, set := fun value s => (value, s.2) }

/-- Discharge one element update to prove the whole array reduction. -/
private theorem fold_correct (xs : List UInt32) (update : UInt32 → UInt32 → UInt32)
    (step : backend.Mut Acc UInt32 → backend.Exp Acc UInt32 → backend.Stm Acc Unit)
    (hstep : ∀ a x, step acc (fun _ => some x) (a, ()) = some ((), (update a x, ()))) :
    ((backend.withAccumulator (backend.u32 0) fun sum => backend.forArray (xs |>.toArray) (step sum))
      |> Semantics.execute) = some (xs |>.foldl update 0) := by
  let updateState := fun (s : Acc) x => (update s.1 x, s.2)
  have loop := Semantics.forArray_eq_foldl (xs |>.toArray) (step acc) updateState
    (by intro x s; exact hstep s.1 x) (0, ())
  have hfold := List.foldl_hom (fun a : UInt32 => (a, ())) (g₁ := update)
    (g₂ := updateState) (l := xs) (init := 0) (by intros; rfl)
  unfold Semantics.execute
  rw [Semantics.withAccumulator_eq_some 0 _ () () _ (by
    simpa only [acc, List.foldl_toArray, hfold] using loop)]
  rfl

theorem sum_correct (xs : List UInt32) :
    (xs |>.toArray |> Kernel.sum backend |> Semantics.execute) = some (Spec.sum xs) := by
  apply fold_correct xs (· + ·)
  intros; rfl

theorem sumOfSquares_correct (xs : List UInt32) :
    (xs |>.toArray |> Kernel.sumOfSquares backend |> Semantics.execute) =
      some (Spec.sumOfSquares xs) := by
  simp only [Spec.sumOfSquares, List.foldl_map]
  apply fold_correct
  intros; rfl

theorem sumOfSquaresEven_correct (xs : List UInt32) :
    (xs |>.toArray |> Kernel.sumOfSquaresEven backend |> Semantics.execute) =
      some (Spec.sumOfSquaresEven xs) := by
  simp only [Spec.sumOfSquaresEven, Spec.sumOfSquares, List.foldl_map, List.foldl_filter]
  apply fold_correct
  intro a x
  by_cases even : x % 2 = 0 <;> simp [Cde.addAssign, acc, even] <;> rfl

theorem maps_correct (xs : List UInt32) :
    (xs |>.toArray |> Kernel.maps backend |> Semantics.execute) = some (Spec.maps xs) := by
  simp only [Spec.maps, Spec.sum, List.foldl_map]
  apply fold_correct
  intro a x
  change some ((), (a + x * 1 * 2 * 3 * 4 * 5 * 6 * 7, ())) = _
  simp [UInt32.mul_assoc]

theorem filters_correct (xs : List UInt32) :
    (xs |>.toArray |> Kernel.filters backend |> Semantics.execute) = some (Spec.filters xs) := by
  simp only [Spec.filters, Spec.sum, List.foldl_filter]
  apply fold_correct
  intro a x
  by_cases h : 7 < x
  · have below (n : UInt32) (hn : n ≤ 7) := UInt32.lt_of_le_of_lt hn h
    simp [Cde.addAssign, acc, h, below 1 (by decide), below 2 (by decide),
      below 3 (by decide), below 4 (by decide), below 5 (by decide), below 6 (by decide)]
  · simp [Cde.addAssign, acc, h]

end LeanGen.Examples.Strymonas.Benchmarks
