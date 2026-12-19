import LeanGen.Cde.ScalarRepresentation

/-! Bit patterns of scalar conversions, shared by the final interpreters. -/

set_option autoImplicit false

namespace LeanGen.Native

theorem int_conversion (k l : Cde.IntType) (x : k.denote) :
    l.toBitVec ((Cde.Scalar.int k).convert (.int l) x) =
    (if k.isSigned then (k.toBitVec x).signExtend 64 else (k.toBitVec x).setWidth 64).setWidth l.width := by
  have h (v : BitVec Cde.IntType.i64.width) : v.signExtend 64 = v := BitVec.signExtend_eq v
  cases k <;> cases l <;> first | rfl | (rw [ite_eq_left (by decide), h]; rfl)

theorem truncate_sign {a b : Nat} (le : b ≤ a) (x : BitVec a) :
    (x.signExtend 64).setWidth b = (x.setWidth 64).setWidth b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, show i < a by omega]

theorem conversion_self (k : Cde.Scalar) (x : k.denote) : k.convert k x = x := by
  cases k with
  | int i =>
    have le : i.width ≤ 64 := (Cde.Scalar.int i).width_bounds.2
    apply Cde.IntType.toBitVec_inj.mp
    rw [int_conversion]
    split
    · rw [truncate_sign (Nat.le_refl _), BitVec.setWidth_setWidth_of_le _ le, BitVec.setWidth_eq]
    all_goals rw [BitVec.setWidth_setWidth_of_le _ le, BitVec.setWidth_eq]
  | _ => rfl

end LeanGen.Native
