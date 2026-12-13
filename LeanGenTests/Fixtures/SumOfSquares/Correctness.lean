import LeanGenTests.Fixtures.SumOfSquares.Kernel
import LeanGenTests.Fixtures.SumOfSquares.Spec
import LeanGen.Semantics.ArrayFold
import LeanGen.Semantics.Proc

set_option autoImplicit false

namespace LeanGenTests.Fixtures.SumOfSquares
open LeanGen

open Semantics (backend withAccumulator_forArray_eq_foldl)

theorem sumOfSquaresFrom_correct {k : Cde.Scalar} (xs : List k.denote) (initial : k.denote) :
    (xs.toArray |> Semantics.array (t := .scalar k) |> Kernel.sumOfSquaresFrom backend initial
      |> Semantics.execute) =
      .ok (xs.foldl (fun a x => (Semantics.scalarNum k).add a ((Semantics.scalarNum k).mul x x)) initial) := by
  exact withAccumulator_forArray_eq_foldl (k := k) (r := k) xs initial _
    (fun sum x => backend.addAssign sum (backend.mul x x)) (by intros; rfl)

/-- The reduction uses only literal zero, multiplication and addition. Each built-in
scalar's semantic family specializes this theorem to its ordinary Lean arithmetic. -/
theorem sumOfSquares_correct {k : Cde.Scalar} (xs : List k.denote) :
    letI : OfNat k.denote 0 := ⟨k.ofNat 0⟩
    letI : Add k.denote := ⟨(Semantics.scalarNum k).add⟩
    letI : Mul k.denote := ⟨(Semantics.scalarNum k).mul⟩
    (xs.toArray |> Semantics.array (t := .scalar k)
      |> Kernel.sumOfSquares backend |> Semantics.execute) =
      .ok (Spec.sumOfSquares xs) := by
  simp only [Spec.sumOfSquares, List.foldl_map]
  exact sumOfSquaresFrom_correct xs (k.ofNat 0)

theorem sumOfSquares64_correct (xs : List UInt64) :
    (xs.toArray |> Semantics.array (t := .scalar .u64)
      |> Kernel.sumOfSquares backend |> Semantics.execute) =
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

end LeanGenTests.Fixtures.SumOfSquares
