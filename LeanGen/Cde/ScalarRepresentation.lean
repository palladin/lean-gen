import LeanGen.Cde.Scalar

/-! Scalar representation lemmas for the source evaluator and the raw AArch64 ABI. -/

set_option autoImplicit false

namespace LeanGen.Cde
section
open Float.Model Float.Model.UnpackedFloat

private theorem unpack_reassemble (spec : Format) (b : BitVec spec.numBits) :
    packComponents spec (Sign.ofBitVec (unpackSign b)) (unpackExponent b) (unpackMantissa b) = b := by
  have sign (s : BitVec 1) : (Sign.ofBitVec s).toBitVec = s := by
    rcases s.eq_zero_or_eq_one with h | h <;> rw [h] <;> rfl
  unfold packComponents
  rw [sign]
  unfold unpackSign unpackExponent unpackMantissa
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by omega : spec.mantissaBitsWithoutImplicit +
    spec.exponentBits = spec.mantissaBitsWithoutImplicit + spec.exponentBits)]
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by omega)]
  simp

/-- Decomposing and repacking a valid float preserves its bits, including the sign of zero. -/
private theorem pack_unpack (spec : Format) (b : BitVec spec.numBits) (valid : spec.Valid b) :
    pack spec (unpack spec b) = b := by
  let e := unpackExponent b
  let m := unpackMantissa b
  let sign := Sign.ofBitVec (unpackSign b)
  have he : unpackExponent b = e := rfl
  have hm : unpackMantissa b = m := rfl
  have assemble := unpack_reassemble spec b
  change packComponents spec sign e m = b at assemble
  by_cases inf : e = -1#_
  · by_cases zero : m = 0#_
    · simp only [UnpackedFloat.unpack, he, hm, ite_eq_left inf, ite_eq_left zero, UnpackedFloat.pack, packedInfinity]
      simpa [inf, zero, sign] using assemble
    · simp only [UnpackedFloat.unpack, he, hm, ite_eq_left inf, ite_eq_right zero, UnpackedFloat.pack]
      exact (valid.eq_packedNaN inf zero).symm
  have eBound := e.isLt
  have notMax : e.toNat ≠ 2 ^ spec.exponentBits - 1 := by
    intro eq
    apply inf
    apply BitVec.eq_of_toNat_eq
    simpa [BitVec.neg_one_eq_allOnes] using eq
  have expRange : 2 < 2 ^ spec.exponentBits := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) spec.he
    omega
  by_cases ez : e = 0#_
  · by_cases mz : m = 0#_
    · simp only [UnpackedFloat.unpack, he, hm, ite_eq_right inf, ite_eq_left ez, dite_eq_left mz, UnpackedFloat.pack, packedZero]
      simpa [ez, mz, sign] using assemble
    · have mn : m.toNat ≠ 0 := by
        intro h
        exact mz (BitVec.eq_of_toNat_eq (by simpa using h))
      have hlog := (Nat.log2_lt mn).2 m.isLt
      have short : m.toNat.log2 + 1 ≠ spec.mantissaBits := by unfold Format.mantissaBits; omega
      simp only [UnpackedFloat.unpack, he, hm, ite_eq_right inf, ite_eq_left ez, dite_eq_right mz, UnpackedFloat.pack]
      have exp : (e.toNat - ((spec.exponentBias : Int) + spec.mantissaBitsWithoutImplicit) + 1 +
          spec.exponentBias + spec.mantissaBitsWithoutImplicit).toNat = 1 := by simp [ez]; omega
      simp [exp, show ¬ 2 ^ spec.exponentBits ≤ 1 + 1 by omega, short]
      simpa [ez] using assemble
  · have mRange := m.isLt
    have full : (1#1 ++ m).toNat = 2 ^ spec.mantissaBitsWithoutImplicit + m.toNat := by
      rw [BitVec.toNat_append_eq_mul_add]
      simp
    have hn : (1#1 ++ m).toNat ≠ 0 := by rw [full]; have := Nat.two_pow_pos spec.mantissaBitsWithoutImplicit; omega
    have log : (1#1 ++ m).toNat.log2 = spec.mantissaBitsWithoutImplicit := by
      apply (Nat.log2_eq_iff hn).2
      rw [full, Nat.pow_succ]
      omega
    have exp : (e.toNat - ((spec.exponentBias : Int) + spec.mantissaBitsWithoutImplicit) +
        spec.exponentBias + spec.mantissaBitsWithoutImplicit).toNat = e.toNat := by omega
    have low : BitVec.ofNat spec.mantissaBitsWithoutImplicit (1#1 ++ m).toNat = m := by
      apply BitVec.eq_of_toNat_eq
      simp [full, Nat.mod_eq_of_lt mRange]
    simp only [UnpackedFloat.unpack, he, hm, ite_eq_right inf, ite_eq_right ez, UnpackedFloat.pack, exp,
      ite_eq_right (by omega : ¬ 2 ^ spec.exponentBits ≤ e.toNat + 1), log, Format.mantissaBits, Nat.add_comm 1,
      ↓reduceIte, BitVec.ofNat_toNat, BitVec.setWidth_eq, low]
    exact assemble

private theorem float32_round_trip (x : Float32) : Float32.ofBits x.toBits = x := by
  obtain ⟨⟨bits, valid⟩⟩ := x
  apply congrArg Float32.ofModel
  change Float32.Model.mk _ _ = Float32.Model.mk _ _
  congr 1
  exact congrArg UInt32.ofBitVec (pack_unpack _ _ valid)

private theorem float64_round_trip (x : Float) : Float.ofBits x.toBits = x := by
  obtain ⟨⟨bits, valid⟩⟩ := x
  apply congrArg Float.ofModel
  change Float.Model.mk _ _ = Float.Model.mk _ _
  congr 1
  exact congrArg UInt64.ofBitVec (pack_unpack _ _ valid)

private theorem unpack_change_sign {f : Format} {x y : BitVec f.numBits}
    (exp : unpackExponent y = unpackExponent x) (mant : unpackMantissa y = unpackMantissa x)
    (sign : Sign.ofBitVec (unpackSign y) = -(Sign.ofBitVec (unpackSign x))) :
    UnpackedFloat.unpack f y = (UnpackedFloat.unpack f x).neg := by
  simp only [UnpackedFloat.unpack, exp, mant, sign]
  repeat' first | rfl | split

private theorem flip32 (x : BitVec 32) :
    UnpackedFloat.unpack Format.binary32 (x ^^^ 0x80000000) = (UnpackedFloat.unpack Format.binary32 x).neg := by
  apply unpack_change_sign
  · change (x ^^^ 0x80000000).extractLsb' 23 8 = x.extractLsb' 23 8
    rw [BitVec.extractLsb'_xor]
    exact BitVec.xor_zero
  · change (x ^^^ 0x80000000).extractLsb' 0 23 = x.extractLsb' 0 23
    rw [BitVec.extractLsb'_xor]
    exact BitVec.xor_zero
  · change Sign.ofBitVec ((x ^^^ 0x80000000).extractLsb' 31 1) = -(Sign.ofBitVec (x.extractLsb' 31 1))
    rw [BitVec.extractLsb'_xor]
    rcases (x.extractLsb' 31 1).eq_zero_or_eq_one with h | h <;> rw [h] <;> rfl

private theorem flip64 (x : BitVec 64) :
    UnpackedFloat.unpack Format.binary64 (x ^^^ 0x8000000000000000) = (UnpackedFloat.unpack Format.binary64 x).neg := by
  apply unpack_change_sign
  · change (x ^^^ 0x8000000000000000).extractLsb' 52 11 = x.extractLsb' 52 11
    rw [BitVec.extractLsb'_xor]
    exact BitVec.xor_zero
  · change (x ^^^ 0x8000000000000000).extractLsb' 0 52 = x.extractLsb' 0 52
    rw [BitVec.extractLsb'_xor]
    exact BitVec.xor_zero
  · change Sign.ofBitVec ((x ^^^ 0x8000000000000000).extractLsb' 63 1) = -(Sign.ofBitVec (x.extractLsb' 63 1))
    rw [BitVec.extractLsb'_xor]
    rcases (x.extractLsb' 63 1).eq_zero_or_eq_one with h | h <;> rw [h] <;> rfl

private theorem unpack_normalize (spec : Format) (b : BitVec spec.numBits)
    (nan : UnpackedFloat.unpack spec (packedNaN spec) = .notANumber) :
    UnpackedFloat.unpack spec (UnpackedFloat.pack spec (UnpackedFloat.unpack spec b)) =
      UnpackedFloat.unpack spec b := by
  by_cases invalid : unpackExponent b = -1#_ ∧ unpackMantissa b ≠ 0#_
  · have u : UnpackedFloat.unpack spec b = .notANumber := by simp [UnpackedFloat.unpack, invalid.1, invalid.2]
    rw [u]
    exact nan
  · rw [pack_unpack spec b ⟨fun e m => (invalid ⟨e, m⟩).elim⟩]

/-- AArch64 sign-bit negation decodes to Lean negation for every binary32 bit pattern. -/
theorem ofBits_neg_f32 (v : UInt32) : Float32.ofBits (v ^^^ 0x80000000) = -(Float32.ofBits v) := by
  apply congrArg Float32.ofModel
  apply congrArg Float32.Model.pack
  change UnpackedFloat.unpack Format.binary32 (v.toBitVec ^^^ 0x80000000) =
    (UnpackedFloat.unpack Format.binary32
      (UnpackedFloat.pack Format.binary32 (UnpackedFloat.unpack Format.binary32 v.toBitVec))).neg
  rw [unpack_normalize _ _ (by rfl)]
  exact flip32 _

/-- AArch64 sign-bit negation decodes to Lean negation for every binary64 bit pattern. -/
theorem ofBits_neg_f64 (v : UInt64) : Float.ofBits (v ^^^ 0x8000000000000000) = -(Float.ofBits v) := by
  apply congrArg Float.ofModel
  apply congrArg Float.Model.pack
  change UnpackedFloat.unpack Format.binary64 (v.toBitVec ^^^ 0x8000000000000000) =
    (UnpackedFloat.unpack Format.binary64
      (UnpackedFloat.pack Format.binary64 (UnpackedFloat.unpack Format.binary64 v.toBitVec))).neg
  rw [unpack_normalize _ _ (by rfl)]
  exact flip64 _

end

/-- Integer object bits, independent of signedness. -/
def IntType.toBitVec : (k : IntType) → k.denote → BitVec k.width
  | .u8 | .u16 | .u32 | .u64 | .i8 | .i16 | .i32 | .i64 => fun x => x.toBitVec

private theorem from_unsigned {w : Nat} (x : BitVec w) :
    ((x.toNat : Int) % (2 ^ w : Nat)).toNat = x.toNat := by
  rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast x.isLt)]
  rfl

private theorem from_signed {w : Nat} (x : BitVec w) :
    (x.toInt % (2 ^ w : Nat)).toNat = x.toNat := by
  simp only [Int.natCast_pow, Int.cast_ofNat_Int, BitVec.toInt_emod_two_pow, Int.toNat_natCast]

theorem IntType.toBits_eq {k : IntType} (x : k.denote) :
    (Scalar.int k).toBits x = (k.toBitVec x).toNat := by
  cases k <;> first | apply from_unsigned | apply from_signed

theorem IntType.toBitVec_inj {k : IntType} {x y : k.denote} :
    k.toBitVec x = k.toBitVec y ↔ x = y := by
  cases k <;> first
    | exact UInt8.toBitVec_inj
    | exact UInt16.toBitVec_inj
    | exact UInt32.toBitVec_inj
    | exact UInt64.toBitVec_inj
    | exact Int8.toBitVec_inj
    | exact Int16.toBitVec_inj
    | exact Int32.toBitVec_inj
    | exact Int64.toBitVec_inj

private theorem truncate_nat (w n : Nat) :
    BitVec.ofNat w (((n : Int) % (2 ^ w : Nat)).toNat) = BitVec.ofNat w n := by
  rw [← Int.natCast_emod, Int.toNat_natCast]
  apply BitVec.eq_of_toNat_eq
  simp

theorem IntType.toBitVec_ofBits (k : IntType) (n : Nat) :
    k.toBitVec ((Scalar.int k).ofBits n) = BitVec.ofNat k.width n := by
  cases k <;> first | rfl | apply truncate_nat

/-- Encoding a scalar produces a finite word of exactly its declared width. -/
theorem Scalar.toBits_lt (k : Scalar) (x : k.denote) : k.toBits x < 2 ^ k.width := by
  cases k with
  | int i => rw [IntType.toBits_eq]; exact (i.toBitVec x).isLt
  | f32 => exact x.toBits.toNat_lt_size
  | f64 => exact x.toBits.toNat_lt_size

theorem Scalar.width_bounds (k : Scalar) : 0 < k.width ∧ k.width ≤ 64 := by
  cases k with
  | int i => cases i <;> decide
  | _ => decide

/-- All scalar encodings fit in one ABI word, including negative integer bit patterns. -/
theorem Scalar.toBits_toUInt64 (k : Scalar) (x : k.denote) :
    (k.toBits x).toUInt64.toNat = k.toBits x := by
  have bound : k.toBits x < UInt64.size :=
    Nat.lt_of_lt_of_le (k.toBits_lt x) (Nat.pow_le_pow_right (by decide) k.width_bounds.2)
  exact UInt64.toNat_ofNat_of_lt' bound

/-- Decoding the ABI encoding recovers the original Lean scalar. -/
theorem Scalar.ofBits_toBits (k : Scalar) (x : k.denote) : k.ofBits (k.toBits x) = x := by
  cases k with
  | int i =>
    apply IntType.toBitVec_inj.mp
    rw [IntType.toBitVec_ofBits, IntType.toBits_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  | f32 => simpa [ofBits, toBits] using float32_round_trip x
  | f64 => simpa [ofBits, toBits] using float64_round_trip x

end LeanGen.Cde
