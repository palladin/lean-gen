import LeanGen.VerifiedCCde.Preservation.Shift
import LeanGen.ScalarConversion
import LeanGen.RuntimeCorrectness

/-! The bit patterns of conversions in the typed C tree. Signed widening uses
the value of the signed C expression. Truncation uses the low bits directly. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

variable {w : World} {f : Store} {a : Expr} {i j : Cde.IntType} {x : i.denote}

theorem castValue {z : Int} (target : LP64 w) (j : Cde.IntType) (ty : intTy a.ty = true)
    (val : Computes w f a z) :
    Computes w f (value (scalar (.int j)) (.conv .cast a true false)) (wrapU j.width z) := by
  have cv : ∃ t, scalar (.int j) = qual (.int t) ∧ convInt w.program.target t z = wrapU j.width z := by
    rw [show w.program.target = .x86_64_linux from target]
    cases j <;> exact ⟨_, rfl, rfl⟩
  obtain ⟨_, dst, eq⟩ := cv
  exact Computes.cast val ty dst eq

theorem Integer.castUnsigned (target : LP64 w) (j : Cde.IntType) (h : Integer w f a i x) :
    Bits w f (cast (scalar (.int j)) a) (.int j)
      (((i.toBitVec x).setWidth 64).setWidth j.width) := by
  have ty : intTy a.ty = true := by rw [h.type]; cases i <;> rfl
  have same (eq : (scalar (.int j)).same a.ty = true) :
      scalar (.int i) = scalar (.int j) ∧ i.width = j.width := by
    rw [h.type] at eq
    cases i <;> cases j <;> first | exact ⟨rfl, rfl⟩ | contradiction
  unfold cast
  split
  · rename_i eq
    obtain ⟨st, widths⟩ := same eq
    refine ⟨h.type.trans st, ?_⟩
    change Computes w f a ((((i.toBitVec x).setWidth 64).setWidth j.width).toNat : Int)
    rw [← widths, BitVec.setWidth_setWidth_of_le _ (show i.width ≤ 64 from
      (Cde.Scalar.int i).width_bounds.2), BitVec.setWidth_eq]
    exact h.val
  · refine ⟨rfl, ?_⟩
    have val : Computes w f a ((i.toBitVec x).toNat : Int) := h.val
    change Computes w f _ ((((i.toBitVec x).setWidth 64).setWidth j.width).toNat : Int)
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth_of_le
      (show i.width ≤ 64 from (Cde.Scalar.int i).width_bounds.2), Int.natCast_emod, Int.natCast_pow]
    exact castValue target j ty val

theorem Integer.castSigned (target : LP64 w) (j : Cde.IntType) (h : Integer w f a i x) :
    Bits w f (cast (scalar (.int j)) (signExtend (.int i) a)) (.int j)
      (((i.toBitVec x).signExtend 64).setWidth j.width) := by
  obtain ⟨ty, val⟩ := Bits.signExtend target h
  have diff : (scalar (.int j)).same (signExtend (.int i) a).ty = false := by
    rw [ty]; cases j <;> rfl
  have int : intTy (signExtend (.int i) a).ty = true := by rw [ty]; rfl
  unfold cast
  rw [diff]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨rfl, ?_⟩
  let v := (i.toBitVec x).signExtend 64
  have eq : v.toInt = (i.toBitVec x).toInt :=
    BitVec.toInt_signExtend_of_le (Cde.Scalar.int i).width_bounds.2
  have signed : Computes w f (signExtend (.int i) a) v.toInt := by
    rw [eq]; exact val
  change Computes w f _ ((v.setWidth j.width).toNat : Int)
  rw [BitVec.toNat_setWidth, Int.natCast_emod, Int.natCast_pow]
  have cv := castValue target j int signed
  unfold wrapU at cv
  have dvd : (2 : Int) ^ j.width ∣ 2 ^ 64 := by
    exact_mod_cast Nat.pow_dvd_pow 2 (show j.width ≤ 64 from (Cde.Scalar.int j).width_bounds.2)
  rw [← BitVec.toInt_emod_two_pow, Int.cast_ofNat_Int, Int.emod_emod_of_dvd _ dvd]
  exact cv

theorem Integer.convert (target : LP64 w) (j : Cde.IntType) (h : Integer w f a i x) (s : Context) :
    ∃ b, VerifiedCCde.convert (.int i) (.int j) a s = .ok (b, s) ∧
      Integer w f b j ((Cde.Scalar.int i).convert (.int j) x) := by
  unfold VerifiedCCde.convert
  split
  · rename_i same
    have eq : i = j := by cases i <;> cases j <;> first | rfl | contradiction
    subst j
    rw [Native.conversion_self]
    exact ⟨a, rfl, h⟩
  · let e := if i.isSigned && i.width < j.width then signExtend (.int i) a else a
    refine ⟨cast (scalar (.int j)) e, rfl, ?_⟩
    unfold Integer
    rw [Native.int_conversion]
    unfold e
    by_cases sign : i.isSigned
    · by_cases wider : i.width < j.width
      · simp only [sign, wider, decide_true, Bool.and_self, ↓reduceIte]
        exact Integer.castSigned target j h
      · simp only [sign, wider, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          Native.truncate_sign (Nat.le_of_not_gt wider)]
        exact Integer.castUnsigned target j h
    · simp [sign]
      exact Integer.castUnsigned target j h

end LeanGen.VerifiedCCde.Preservation
