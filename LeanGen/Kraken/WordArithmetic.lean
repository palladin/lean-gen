import Init.Data.BitVec.Lemmas

/-! Shared arithmetic for 64-bit registers. Each target proves how its own
instructions extend, divide, and narrow their operands. -/

set_option autoImplicit false

namespace LeanGen.Native

theorem setWidth_sub {n : Nat} (h : n ≤ 64) (x y : BitVec 64) :
    (x - y).setWidth n = x.setWidth n - y.setWidth n := by
  have eq := BitVec.setWidth_add (x - y) y h
  rw [BitVec.sub_add_cancel] at eq
  rw [eq, BitVec.add_sub_cancel]

/-- The native unsigned quotient is zero for a zero divisor. -/
def divU (x y : BitVec 64) := if y == 0 then 0 else x / y

/-- Signed division also yields zero for a zero divisor. -/
def divS (x y : BitVec 64) := if y == 0 then 0 else x.sdiv y

theorem divU_eq (x y : BitVec 64) : divU x y = x / y := by
  by_cases z : y = 0#64 <;> simp [divU, z, BitVec.udiv_zero]

theorem divS_eq (x y : BitVec 64) : divS x y = x.sdiv y := by
  by_cases z : y = 0#64 <;> simp [divS, z, BitVec.sdiv_zero]

/-- Subtracting the quotient times the divisor gives the unsigned remainder. -/
theorem urem_eq (x y : BitVec 64) : x - divU x y * y = x % y := by
  have eq : x % y + divU x y * y = x := by
    rw [divU_eq, BitVec.umod_def, BitVec.udiv_def]
    have right := BitVec.ofNat_toNat 64 y
    rw [BitVec.setWidth_eq] at right
    conv => lhs; rhs; rhs; rw [← right]
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, Nat.mul_comm (x.toNat / y.toNat),
      Nat.mod_add_div, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact (congrArg (fun z => z - divU x y * y) eq.symm).trans (BitVec.add_sub_cancel ..)

/-- Sign extension preserves the quotient after truncation to the source width. -/
theorem signed_div {n : Nat} (le : n ≤ 64) (x y : BitVec n) :
    ((x.signExtend 64).sdiv (y.signExtend 64)).setWidth n = x.sdiv y := by
  have dvd := Nat.pow_dvd_pow 2 le
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_setWidth, ← Int.bmod_bmod_of_dvd dvd, ← BitVec.toInt_eq_toNat_bmod,
    BitVec.toInt_sdiv, BitVec.toInt_signExtend_of_le le, BitVec.toInt_signExtend_of_le le,
    Int.bmod_bmod_of_dvd dvd, BitVec.toInt_sdiv]

/-- Zero extension preserves unsigned division at the original width. -/
theorem unsigned_div {n : Nat} (le : n ≤ 64) (x y : BitVec n) :
    ((x.setWidth 64) / (y.setWidth 64)).setWidth n = x / y := by
  rw [BitVec.udiv_def, BitVec.setWidth_ofNat_of_le le, BitVec.toNat_setWidth,
    BitVec.toNat_setWidth, Nat.mod_eq_of_lt (BitVec.toNat_lt_twoPow_of_le le),
    Nat.mod_eq_of_lt (BitVec.toNat_lt_twoPow_of_le le), BitVec.udiv_def]

/-- Truncating signed remainder commutes with sign extension followed by narrowing. -/
theorem signed_rem {n : Nat} (le : n ≤ 64) (x y : BitVec n) :
    ((x.signExtend 64).srem (y.signExtend 64)).setWidth n = x.srem y := by
  have dvd := Nat.pow_dvd_pow 2 le
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_setWidth, ← Int.bmod_bmod_of_dvd dvd, ← BitVec.toInt_eq_toNat_bmod,
    BitVec.toInt_srem, BitVec.toInt_signExtend_of_le le, BitVec.toInt_signExtend_of_le le,
    ← BitVec.toInt_srem, ← BitVec.toInt_ofInt, BitVec.ofInt_toInt]

/-- Zero extension preserves unsigned remainder at the original width. -/
theorem unsigned_rem {n : Nat} (le : n ≤ 64) (x y : BitVec n) :
    ((x.setWidth 64) % (y.setWidth 64)).setWidth n = x % y := by
  rw [BitVec.umod_def, BitVec.setWidth_ofNat_of_le le, BitVec.toNat_setWidth,
    BitVec.toNat_setWidth, Nat.mod_eq_of_lt (BitVec.toNat_lt_twoPow_of_le le),
    Nat.mod_eq_of_lt (BitVec.toNat_lt_twoPow_of_le le), BitVec.umod_def]

end LeanGen.Native
