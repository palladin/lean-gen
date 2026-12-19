import Init.Data.BitVec.Lemmas

/-! Bit-vector identities for Cde integer operations lowered to unsigned 64-bit C arithmetic. -/

set_option autoImplicit false

namespace LeanGen.Native

theorem setWidth_sub {n : Nat} (h : n ≤ 64) (x y : BitVec 64) :
    (x - y).setWidth n = x.setWidth n - y.setWidth n := by
  have eq := BitVec.setWidth_add (x - y) y h
  rw [BitVec.sub_add_cancel] at eq
  rw [eq, BitVec.add_sub_cancel]

/-- Zero extension preserves unsigned division at the original width. -/
theorem unsigned_div {n : Nat} (le : n ≤ 64) (x y : BitVec n) :
    ((x.setWidth 64) / (y.setWidth 64)).setWidth n = x / y := by
  rw [BitVec.udiv_def, BitVec.setWidth_ofNat_of_le le, BitVec.toNat_setWidth,
    BitVec.toNat_setWidth, Nat.mod_eq_of_lt (BitVec.toNat_lt_twoPow_of_le le),
    Nat.mod_eq_of_lt (BitVec.toNat_lt_twoPow_of_le le), BitVec.udiv_def]

/-- Zero extension preserves unsigned remainder at the original width. -/
theorem unsigned_rem {n : Nat} (le : n ≤ 64) (x y : BitVec n) :
    ((x.setWidth 64) % (y.setWidth 64)).setWidth n = x % y := by
  rw [BitVec.umod_def, BitVec.setWidth_ofNat_of_le le, BitVec.toNat_setWidth,
    BitVec.toNat_setWidth, Nat.mod_eq_of_lt (BitVec.toNat_lt_twoPow_of_le le),
    Nat.mod_eq_of_lt (BitVec.toNat_lt_twoPow_of_le le), BitVec.umod_def]

end LeanGen.Native
