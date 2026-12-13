import LeanGen.Examples.Strymonas.Benchmarks.PairCorrectness
import LeanGen.Examples.Strymonas.Benchmarks.CursorCorrectness
import LeanGen.Semantics.ArrayFold

set_option autoImplicit false

namespace LeanGen.Examples.Strymonas.Benchmarks

open Semantics (backend withAccumulator_forArray_eq_foldl)

theorem sum_correct (xs : List Int32) :
    (xs.toArray |> Semantics.array (t := .i32) |> Kernel.sum backend |> Semantics.execute) =
      .ok (Spec.sum xs) := by
  apply withAccumulator_forArray_eq_foldl (k := .i32) (r := .i64) xs 0 (fun a x => a + x.toInt64)
  intros; rfl

theorem sumOfSquares_correct (xs : List Int32) :
    (xs.toArray |> Semantics.array (t := .i32) |> Kernel.sumOfSquares backend |> Semantics.execute) =
      .ok (Spec.sumOfSquares xs) := by
  simp only [Spec.sumOfSquares, Spec.sum, List.foldl_map]
  apply withAccumulator_forArray_eq_foldl (k := .i32) (r := .i64) xs 0
  intros; rfl

/-- Conversion preserves the low bit, including for negative signed inputs. -/
private theorem even_cast (x : Int32) :
    (x.toInt64.toUInt64.toUInt32 % 2 == 0) = (x % 2 == 0) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← Int32.toInt_inj, Int32.toInt_mod,
    ← UInt32.toNat_inj, UInt32.toNat_mod, UInt64.toNat_toUInt32]
  change x.toInt64.toUInt64.toNat % 2^32 % 2 = 0 ↔ x.toInt.tmod 2 = 0
  rw [← Int.dvd_iff_tmod_eq_zero, Int.dvd_iff_emod_eq_zero]
  have h := BitVec.toInt_emod_two_pow x.toInt64.toBitVec
  rw [Int64.toInt_toBitVec, Int64.toNat_toBitVec, Int32.toInt_toInt64] at h
  omega

theorem sumOfSquaresEven_correct (xs : List Int32) :
    (xs.toArray |> Semantics.array (t := .i32) |> Kernel.sumOfSquaresEven backend |> Semantics.execute) =
      .ok (Spec.sumOfSquaresEven xs) := by
  simp only [Spec.sumOfSquaresEven, Spec.sumOfSquares, Spec.sum, List.foldl_map, List.foldl_filter]
  apply withAccumulator_forArray_eq_foldl (k := .i32) (r := .i64) xs 0
  intro a x
  change (if (x.toInt64.toUInt64.toUInt32 % 2 == 0) then _ else _) = _
  rw [even_cast]
  split <;> rfl

end LeanGen.Examples.Strymonas.Benchmarks
