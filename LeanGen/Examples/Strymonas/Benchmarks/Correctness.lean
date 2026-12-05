import LeanGen.Examples.Strymonas.Benchmarks.PairCorrectness
import LeanGen.Examples.Strymonas.Benchmarks.CursorCorrectness

set_option autoImplicit false

namespace LeanGen.Examples.Strymonas.Benchmarks

open Semantics (backend)

private abbrev Acc (α : Type) := α × Unit

private def acc {α : Type} : Semantics.Location (Acc α) α :=
  { get := Prod.fst, set := fun value s => (value, s.2) }

/-- Discharge one element update to prove the whole array reduction. -/
private theorem fold_correct {k : Cde.Scalar} (xs : List k.denote) (initial : k.denote)
    (update : k.denote → k.denote → k.denote)
    (step : backend.Mut (Acc k.denote) (.scalar k) → backend.Exp (Acc k.denote) (.scalar k) →
      backend.Stm (Acc k.denote) .unit)
    (hstep : ∀ a x, step acc (fun _ => some x) (a, ()) = some ((), (update a x, ()))) :
    ((backend.withAccumulator (t := .scalar k) (fun _ => some initial) fun sum =>
      backend.forArray (t := .scalar k) (xs |>.toArray) (step sum))
      |> Semantics.execute) = some (xs |>.foldl update initial) := by
  let updateState := fun (s : Acc k.denote) x => (update s.1 x, s.2)
  have loop := Semantics.forArray_eq_foldl (t := .scalar k) (xs |>.toArray) (step acc) updateState
    (by intro x s; exact hstep s.1 x) (initial, ())
  have hfold := List.foldl_hom (fun a : k.denote => (a, ())) (g₁ := update)
    (g₂ := updateState) (l := xs) (init := initial) (by intros; rfl)
  unfold Semantics.execute
  rw [Semantics.withAccumulator_eq_some (t := .scalar k) initial _ () () _ (by
    simpa only [acc, List.foldl_toArray, hfold] using loop)]
  rfl

theorem sum_correct (xs : List UInt32) :
    (xs |>.toArray |> Kernel.sum backend |> Semantics.execute) = some (Spec.sum xs) := by
  apply fold_correct (k := .u32) xs 0 (· + ·)
  intros; rfl

/-- The reduction uses only literal zero, multiplication and addition. Each built-in
scalar's semantic family specializes this theorem to its ordinary Lean arithmetic. -/
theorem sumOfSquares_correct {k : Cde.Scalar} (xs : List k.denote) :
    letI : OfNat k.denote 0 := ⟨k.ofNat 0⟩
    letI : Add k.denote := ⟨(Semantics.scalarNum k).add⟩
    letI : Mul k.denote := ⟨(Semantics.scalarNum k).mul⟩
    (xs |>.toArray |> Kernel.sumOfSquares (k := k) backend |> Semantics.execute) =
      some (Spec.sumOfSquares xs) := by
  simp only [Spec.sumOfSquares, List.foldl_map]
  apply fold_correct (k := k) xs (k.ofNat 0)
  intros; rfl

theorem sumOfSquares64_correct (xs : List UInt64) :
    (xs |>.toArray |> Kernel.sumOfSquares (k := .u64) backend |> Semantics.execute) =
      some (Spec.sumOfSquares xs) :=
  sumOfSquares_correct (k := .u64) xs

theorem sumOfSquaresEven_correct (xs : List UInt32) :
    (xs |>.toArray |> Kernel.sumOfSquaresEven backend |> Semantics.execute) =
      some (Spec.sumOfSquaresEven xs) := by
  simp only [Spec.sumOfSquaresEven, Spec.sumOfSquares, List.foldl_map, List.foldl_filter]
  apply fold_correct (k := .u32) xs 0
  intro a x
  by_cases even : x % 2 = 0 <;> simp [Cde.addAssign, acc, even] <;> rfl

end LeanGen.Examples.Strymonas.Benchmarks
