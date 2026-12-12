import LeanGen.Examples.Strymonas.Benchmarks.PairCorrectness
import LeanGen.Examples.Strymonas.Benchmarks.CursorCorrectness
import LeanGen.Semantics.Proc

set_option autoImplicit false

namespace LeanGen.Examples.Strymonas.Benchmarks

open Semantics (backend)

private abbrev Acc (k : Cde.Scalar) := Cde.Region.local (.scalar k) .closed

private abbrev acc {k : Cde.Scalar} : backend.Local (Acc k) (.scalar k) :=
  Semantics.localOf
    { get := Prod.fst, set := fun value s => (value, s.2) }

/-- Discharge one element update to prove the whole array reduction. -/
private theorem fold_correct {k : Cde.Scalar} (xs : List k.denote) (initial : k.denote)
    (update : k.denote → k.denote → k.denote)
    (step : backend.Local (Acc k) (.scalar k) → backend.Exp (Acc k) (.scalar k) →
      backend.Stm (Acc k) .unit)
    (hstep : ∀ a x, step acc (fun _ => .ok x) (a, ()) = .ok ((), (update a x, ()))) :
    ((backend.withAccumulator (σ := .closed) (t := .scalar k) (fun _ => .ok initial) fun sum =>
      backend.forArray (Semantics.array (t := .scalar k) xs.toArray) (step sum))
      |> Semantics.execute) = .ok (xs |>.foldl update initial) := by
  let updateState := fun (s : (Acc k).denote) x => (update s.1 x, s.2)
  have loop := Semantics.forArray_eq_foldl (Γ := Acc k) (t := .scalar k) (xs |>.toArray) (step acc) updateState
    (by intro x s; exact hstep s.1 x) (initial, ())
  have hfold := List.foldl_hom (fun a : k.denote => (a, ())) (g₁ := update)
    (g₂ := updateState) (l := xs) (init := initial) (by intros; rfl)
  unfold Semantics.execute
  rw [Semantics.withAccumulator_eq_ok (Γ := .closed) (t := .scalar k) initial _ () () _ (by
    simpa only [acc, List.foldl_toArray, hfold] using loop)]
  rfl

theorem sum_correct (xs : List UInt32) :
    (xs |>.toArray |> Semantics.array (t := .u32) |> Kernel.sum backend |> Semantics.execute) = .ok (Spec.sum xs) := by
  apply fold_correct (k := .u32) xs 0 (· + ·)
  intros; rfl

theorem sumOfSquaresFrom_correct {k : Cde.Scalar} (xs : List k.denote) (initial : k.denote) :
    (xs.toArray |> Semantics.array (t := .scalar k) |> Kernel.sumOfSquaresFrom backend initial
      |> Semantics.execute) =
      .ok (xs.foldl (fun a x => (Semantics.scalarNum k).add a ((Semantics.scalarNum k).mul x x)) initial) := by
  exact fold_correct (k := k) xs initial _ (fun sum x => backend.addAssign sum (backend.mul x x))
    (by intros; rfl)

/-- The reduction uses only literal zero, multiplication and addition. Each built-in
scalar's semantic family specializes this theorem to its ordinary Lean arithmetic. -/
theorem sumOfSquares_correct {k : Cde.Scalar} (xs : List k.denote) :
    letI : OfNat k.denote 0 := ⟨k.ofNat 0⟩
    letI : Add k.denote := ⟨(Semantics.scalarNum k).add⟩
    letI : Mul k.denote := ⟨(Semantics.scalarNum k).mul⟩
    (xs |>.toArray |> Semantics.array (t := .scalar k) |> Kernel.sumOfSquares backend |> Semantics.execute) =
      .ok (Spec.sumOfSquares xs) := by
  simp only [Spec.sumOfSquares, List.foldl_map]
  exact sumOfSquaresFrom_correct xs (k.ofNat 0)

theorem sumOfSquares64_correct (xs : List UInt64) :
    (xs |>.toArray |> Semantics.array (t := .scalar .u64) |> Kernel.sumOfSquares backend |> Semantics.execute) =
      .ok (Spec.sumOfSquares xs) :=
  sumOfSquares_correct (k := .u64) xs

/-- The standalone array procedure implements the same list specification. -/
theorem sumOfSquaresProc_correct (xs : Array UInt64) :
    Semantics.evalKernel (Kernel.sumOfSquaresProc 0) xs = .ok (Spec.sumOfSquares xs.toList) := by
  obtain ⟨ys, rfl⟩ : ∃ ys : List UInt64, ys.toArray = xs := ⟨xs.toList, by simp⟩
  with_unfolding_all
    change (if h : ys.toArray.size = ys.toArray.size then _ else _) = _
    rw [dite_eq_left rfl, List.toList_toArray]
    exact sumOfSquares64_correct ys

theorem sumOfSquaresEven_correct (xs : List UInt32) :
    (xs |>.toArray |> Semantics.array (t := .u32) |> Kernel.sumOfSquaresEven backend |> Semantics.execute) =
      .ok (Spec.sumOfSquaresEven xs) := by
  simp only [Spec.sumOfSquaresEven, Spec.sumOfSquares, List.foldl_map, List.foldl_filter]
  apply fold_correct (k := .u32) xs 0
  intro a x
  by_cases even : x % 2 = 0 <;> simp [Cde.addAssign, acc, even] <;> rfl

end LeanGen.Examples.Strymonas.Benchmarks
