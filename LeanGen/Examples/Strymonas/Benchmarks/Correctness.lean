import LeanGen.Examples.Strymonas.Benchmarks.PairCorrectness
import LeanGen.Examples.Strymonas.Benchmarks.CursorCorrectness

set_option autoImplicit false

namespace LeanGen.Examples.Strymonas.Benchmarks

open Semantics (backend)

private abbrev Acc (α : Type) := α × Unit

private def acc {α : Type} : Semantics.Location (Acc α) α :=
  { get := Prod.fst, set := fun value s => (value, s.2) }

/-- Discharge one element update to prove the whole array reduction. -/
private theorem fold_correct {α : Type} [OfNat α 0] (xs : List α) (update : α → α → α)
    (step : backend.Mut (Acc α) α → backend.Exp (Acc α) α → backend.Stm (Acc α) Unit)
    (hstep : ∀ a x, step acc (fun _ => some x) (a, ()) = some ((), (update a x, ()))) :
    ((backend.withAccumulator (fun _ => some (0 : α)) fun sum => backend.forArray (xs |>.toArray) (step sum))
      |> Semantics.execute) = some (xs |>.foldl update 0) := by
  let updateState := fun (s : Acc α) x => (update s.1 x, s.2)
  have loop := Semantics.forArray_eq_foldl (xs |>.toArray) (step acc) updateState
    (by intro x s; exact hstep s.1 x) (0, ())
  have hfold := List.foldl_hom (fun a : α => (a, ())) (g₁ := update)
    (g₂ := updateState) (l := xs) (init := 0) (by intros; rfl)
  unfold Semantics.execute
  rw [Semantics.withAccumulator_eq_some 0 _ () () _ (by
    simpa only [acc, List.foldl_toArray, hfold] using loop)]
  rfl

theorem sum_correct (xs : List UInt32) :
    (xs |>.toArray |> Kernel.sum backend |> Semantics.execute) = some (Spec.sum xs) := by
  apply fold_correct xs (· + ·)
  intros; rfl

/-- The reduction uses only literal zero, multiplication and addition. Each built-in
scalar's semantic family specializes this theorem to its ordinary Lean arithmetic. -/
theorem sumOfSquares_correct {α : Type} [k : Cde.HasScalar α] [OfNat α 0] (xs : List α) :
    letI : Add α := ⟨(Semantics.scalarNum k.type).add⟩
    letI : Mul α := ⟨(Semantics.scalarNum k.type).mul⟩
    (xs |>.toArray |> Kernel.sumOfSquares backend |> Semantics.execute) =
      some (Spec.sumOfSquares xs) := by
  simp only [Spec.sumOfSquares, List.foldl_map]
  apply fold_correct
  intros; rfl

theorem sumOfSquares64_correct (xs : List UInt64) :
    (xs |>.toArray |> Kernel.sumOfSquares backend |> Semantics.execute) =
      some (Spec.sumOfSquares xs) :=
  sumOfSquares_correct xs

theorem sumOfSquaresEven_correct (xs : List UInt32) :
    (xs |>.toArray |> Kernel.sumOfSquaresEven backend |> Semantics.execute) =
      some (Spec.sumOfSquaresEven xs) := by
  simp only [Spec.sumOfSquaresEven, Spec.sumOfSquares, List.foldl_map, List.foldl_filter]
  apply fold_correct
  intro a x
  by_cases even : x % 2 = 0 <;> simp [Cde.addAssign, acc, even] <;> rfl

end LeanGen.Examples.Strymonas.Benchmarks
