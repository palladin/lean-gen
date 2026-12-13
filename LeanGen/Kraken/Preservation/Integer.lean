import LeanGen.Kraken.Preservation.Core

/-! Native fixed-width arithmetic and the scalar value relation. -/

set_option autoImplicit false
namespace LeanGen.AArch64
namespace Preservation

open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)
open AArch64Cde (kernelOperations operand expressionAction statementAction resultAction)

variable {env : Dim.Env} {R S : Relation env} {g : World} {s u z : BuildState} {w : Words}
    {σ : Region} {t : Ty} {d : MachineData}

export LeanGen.Native (nativeWidth divU_eq divS_eq urem_eq signed_div unsigned_div setWidth_sub)

theorem take_width {n : Nat} (x : BitVec 64) : x.take n = x.setWidth n := by
  rw [BitVec.take, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]

theorem narrow_eq {n : Nat} (pos : 0 < n) (le : n ≤ 64) (x : BitVec 64) :
    narrow n x = (x.setWidth n).setWidth 64 := by
  unfold narrow
  split
  · have hn : (n - 1) % 64 + 1 = n := by omega
    change ((x >>> 0).take ((n-1)%64+1)).zeroExtend 64 = _
    rw [hn, BitVec.ushiftRight_zero, take_width]
    try rfl
  · have hn : n = 64 := by omega
    simp [hn]

theorem extend_eq {n : Nat} (pos : 0 < n) (le : n ≤ 64) (x : BitVec 64) :
    extend n x = (x.setWidth n).signExtend 64 := by
  unfold extend
  split
  · have hn : (n - 1) % 64 + 1 = n := by omega
    change ((x >>> 0).take ((n-1)%64+1)).signExtend 64 = _
    rw [hn, BitVec.ushiftRight_zero, take_width]
    try rfl
  · have hn : n = 64 := by omega
    rw [hn, BitVec.setWidth_eq, BitVec.signExtend_eq]

theorem int_iff {k : Cde.IntType} {x : k.denote} {v : UInt64} :
    Raw env g (.scalar (.int k)) x v ↔ v.toBitVec = (k.toBitVec x).setWidth 64 :=
  Native.int_bits_iff

theorem result_iff {k : Cde.IntType} {x : k.denote} {a b : UInt64} {op : Build.Binary} :
    Raw env g (.scalar (.int k)) x (binResult (.scalar (.int k)) op a b) ↔
      (binary k.width op a.toBitVec b.toBitVec).setWidth k.width = k.toBitVec x := by
  have pos : 0 < k.width := (Cde.Scalar.int k).width_bounds.1
  have le : k.width ≤ 64 := (Cde.Scalar.int k).width_bounds.2
  rw [int_iff]
  simp only [binResult, nativeWidth, Cde.Scalar.width, narrow_eq pos le]
  constructor
  · intro eq
    simpa only [BitVec.setWidth_setWidth_of_le _ le, BitVec.setWidth_eq] using
      congrArg (BitVec.setWidth k.width) eq
  · exact fun eq => congrArg (BitVec.setWidth 64) eq

def Arithmetic (k : Cde.IntType) (op : Build.Binary) (fn : k.denote → k.denote → k.denote) : Prop :=
  ∀ {env : Dim.Env} {g : World} {x y : k.denote} {a b : UInt64},
    Raw env g (.scalar (.int k)) x a → Raw env g (.scalar (.int k)) y b →
      Raw env g (.scalar (.int k)) (fn x y) (binResult (.scalar (.int k)) op a b)

theorem int_add (k : Cde.IntType) : Arithmetic k .add (Semantics.scalarNum (.int k)).add := by
  intro env g x y a b hx hy
  have le : k.width ≤ 64 := (Cde.Scalar.int k).width_bounds.2
  rw [result_iff, binary, BitVec.setWidth_add _ _ le, int_iff.mp hx, int_iff.mp hy,
    BitVec.setWidth_setWidth_of_le _ le, BitVec.setWidth_setWidth_of_le _ le,
    BitVec.setWidth_eq, BitVec.setWidth_eq]
  cases k <;> rfl

theorem int_sub (k : Cde.IntType) : Arithmetic k .sub (Semantics.scalarNum (.int k)).sub := by
  intro env g x y a b hx hy
  have le : k.width ≤ 64 := (Cde.Scalar.int k).width_bounds.2
  rw [result_iff, binary, setWidth_sub le, int_iff.mp hx, int_iff.mp hy,
    BitVec.setWidth_setWidth_of_le _ le, BitVec.setWidth_setWidth_of_le _ le,
    BitVec.setWidth_eq, BitVec.setWidth_eq]
  cases k <;> rfl

theorem int_mul (k : Cde.IntType) : Arithmetic k .mul (Semantics.scalarNum (.int k)).mul := by
  intro env g x y a b hx hy
  have le : k.width ≤ 64 := (Cde.Scalar.int k).width_bounds.2
  rw [result_iff, binary, BitVec.setWidth_mul _ _ le, int_iff.mp hx, int_iff.mp hy,
    BitVec.setWidth_setWidth_of_le _ le, BitVec.setWidth_setWidth_of_le _ le,
    BitVec.setWidth_eq, BitVec.setWidth_eq]
  cases k <;> rfl


theorem int_div (k : Cde.IntType) :
    Arithmetic k (if k.isSigned then .sdiv else .udiv) (Semantics.scalarNum (.int k)).div := by
  intro env g x y a b hx hy
  have pos : 0 < k.width := (Cde.Scalar.int k).width_bounds.1
  have le : k.width ≤ 64 := (Cde.Scalar.int k).width_bounds.2
  rw [result_iff, int_iff.mp hx, int_iff.mp hy]
  split
  · rw [binary, divS_eq, extend_eq pos le, extend_eq pos le,
      BitVec.setWidth_setWidth_of_le _ le, BitVec.setWidth_setWidth_of_le _ le,
      BitVec.setWidth_eq, BitVec.setWidth_eq, signed_div le]
    cases k <;> first | rfl | contradiction
  · rw [binary, divU_eq, unsigned_div le]
    cases k <;> first | rfl | contradiction

theorem int_neg (k : Cde.IntType) {x : k.denote} {a : UInt64}
    (h : Raw env g (.scalar (.int k)) x a) :
    Raw env g (.scalar (.int k)) ((Semantics.scalarNum (.int k)).neg x)
      (binResult (.scalar (.int k)) .sub 0 a) := by
  have le : k.width ≤ 64 := (Cde.Scalar.int k).width_bounds.2
  rw [result_iff, binary, int_iff.mp h, setWidth_sub le, BitVec.setWidth_setWidth_of_le _ le,
    BitVec.setWidth_eq, show UInt64.toBitVec 0 = 0#64 from rfl, BitVec.setWidth_zero, BitVec.zero_sub]
  cases k <;> rfl

end Preservation
end LeanGen.AArch64
