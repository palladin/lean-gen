import Init.Data.BitVec.Lemmas

/-! The two machine models compute remainders in 64-bit registers. -/

set_option autoImplicit false

namespace LeanGen.Native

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
