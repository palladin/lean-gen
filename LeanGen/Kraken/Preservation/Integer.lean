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

theorem nativeWidth (k : Cde.Scalar) : (LeanGen.Native.NativeType.scalar k).bytes * 8 = k.width := by
  cases k with
  | int i => cases i <;> rfl
  | _ => rfl

theorem scalarWidth (k : Cde.Scalar) : 0 < k.width ∧ k.width ≤ 64 := by
  cases k with
  | int i => cases i <;> decide
  | _ => decide

theorem take_width {n : Nat} (x : BitVec 64) : x.take n = x.setWidth n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.take, BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero,
    BitVec.toNat_setWidth]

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
    Raw env g (.scalar (.int k)) x v ↔ v.toBitVec = (k.toBitVec x).setWidth 64 := by
  have pos : 0 < k.width := (scalarWidth (.int k)).1
  have le : k.width ≤ 64 := (scalarWidth (.int k)).2
  constructor
  · rintro ⟨⟨_, bound⟩, rfl⟩
    rw [nativeWidth, Cde.Scalar.width] at bound
    change v.toBitVec = (k.toBitVec ((Cde.Scalar.int k).ofBits v.toNat)).setWidth 64
    rw [k.toBitVec_ofBits]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound,
      Nat.mod_eq_of_lt (show v.toNat < 2 ^ 64 from v.toNat_lt_size)]
    rfl
  · intro eq
    have low : v.toNat = (k.toBitVec x).toNat := by
      change v.toBitVec.toNat = _
      rw [eq, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (BitVec.toNat_lt_twoPow_of_le le)]
    refine ⟨?_, ?_⟩
    · unfold Admissible
      rw [nativeWidth, low]
      exact ⟨pos, (k.toBitVec x).isLt⟩
    · change (Cde.Scalar.int k).ofBits v.toNat = x
      rw [low, ← Cde.IntType.toBits_eq, Cde.Scalar.ofBits_toBits]

theorem setWidth_sub {n : Nat} (h : n ≤ 64) (x y : BitVec 64) :
    (x - y).setWidth n = x.setWidth n - y.setWidth n := by
  have eq := BitVec.setWidth_add (x - y) y h
  rw [BitVec.sub_add_cancel] at eq
  rw [eq, BitVec.add_sub_cancel]

theorem result_iff {k : Cde.IntType} {x : k.denote} {a b : UInt64} {op : Build.Binary} :
    Raw env g (.scalar (.int k)) x (binResult (.scalar (.int k)) op a b) ↔
      (binary k.width op a.toBitVec b.toBitVec).setWidth k.width = k.toBitVec x := by
  have pos : 0 < k.width := (scalarWidth (.int k)).1
  have le : k.width ≤ 64 := (scalarWidth (.int k)).2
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
  have le : k.width ≤ 64 := (scalarWidth (.int k)).2
  rw [result_iff, binary, BitVec.setWidth_add _ _ le, int_iff.mp hx, int_iff.mp hy,
    BitVec.setWidth_setWidth_of_le _ le, BitVec.setWidth_setWidth_of_le _ le,
    BitVec.setWidth_eq, BitVec.setWidth_eq]
  cases k <;> rfl

theorem int_sub (k : Cde.IntType) : Arithmetic k .sub (Semantics.scalarNum (.int k)).sub := by
  intro env g x y a b hx hy
  have le : k.width ≤ 64 := (scalarWidth (.int k)).2
  rw [result_iff, binary, setWidth_sub le, int_iff.mp hx, int_iff.mp hy,
    BitVec.setWidth_setWidth_of_le _ le, BitVec.setWidth_setWidth_of_le _ le,
    BitVec.setWidth_eq, BitVec.setWidth_eq]
  cases k <;> rfl

theorem int_mul (k : Cde.IntType) : Arithmetic k .mul (Semantics.scalarNum (.int k)).mul := by
  intro env g x y a b hx hy
  have le : k.width ≤ 64 := (scalarWidth (.int k)).2
  rw [result_iff, binary, BitVec.setWidth_mul _ _ le, int_iff.mp hx, int_iff.mp hy,
    BitVec.setWidth_setWidth_of_le _ le, BitVec.setWidth_setWidth_of_le _ le,
    BitVec.setWidth_eq, BitVec.setWidth_eq]
  cases k <;> rfl


theorem divU_eq (x y : BitVec 64) : divU x y = x / y := by
  by_cases z : y = 0#64 <;> simp [divU, z, BitVec.udiv_zero]

theorem divS_eq (x y : BitVec 64) : divS x y = x.sdiv y := by
  by_cases z : y = 0#64 <;> simp [divS, z, BitVec.sdiv_zero]

theorem urem_eq (x y : BitVec 64) : x - divU x y * y = x % y := by
  have eq : x % y + divU x y * y = x := by
    rw [divU_eq, BitVec.umod_def, BitVec.udiv_def]
    have right := BitVec.ofNat_toNat 64 y
    rw [BitVec.setWidth_eq] at right
    conv => lhs; rhs; rhs; rw [← right]
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, Nat.mul_comm (x.toNat / y.toNat),
      Nat.mod_add_div, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact (congrArg (fun z => z - divU x y * y) eq.symm).trans (BitVec.add_sub_cancel ..)

theorem signed_div {n : Nat} (le : n ≤ 64) (x y : BitVec n) :
    ((x.signExtend 64).sdiv (y.signExtend 64)).setWidth n = x.sdiv y := by
  have dvd := Nat.pow_dvd_pow 2 le
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_setWidth, ← Int.bmod_bmod_of_dvd dvd, ← BitVec.toInt_eq_toNat_bmod,
    BitVec.toInt_sdiv, BitVec.toInt_signExtend_of_le le, BitVec.toInt_signExtend_of_le le,
    Int.bmod_bmod_of_dvd dvd, BitVec.toInt_sdiv]

theorem unsigned_div {n : Nat} (le : n ≤ 64) (x y : BitVec n) :
    ((x.setWidth 64) / (y.setWidth 64)).setWidth n = x / y := by
  rw [BitVec.udiv_def, BitVec.setWidth_ofNat_of_le le, BitVec.toNat_setWidth,
    BitVec.toNat_setWidth, Nat.mod_eq_of_lt (BitVec.toNat_lt_twoPow_of_le le),
    Nat.mod_eq_of_lt (BitVec.toNat_lt_twoPow_of_le le), BitVec.udiv_def]

theorem int_div (k : Cde.IntType) :
    Arithmetic k (if k.isSigned then .sdiv else .udiv) (Semantics.scalarNum (.int k)).div := by
  intro env g x y a b hx hy
  have pos : 0 < k.width := (scalarWidth (.int k)).1
  have le : k.width ≤ 64 := (scalarWidth (.int k)).2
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
  have le : k.width ≤ 64 := (scalarWidth (.int k)).2
  rw [result_iff, binary, int_iff.mp h, setWidth_sub le, BitVec.setWidth_setWidth_of_le _ le,
    BitVec.setWidth_eq, show UInt64.toBitVec 0 = 0#64 from rfl, BitVec.setWidth_zero, BitVec.zero_sub]
  cases k <;> rfl

end Preservation
end LeanGen.AArch64
