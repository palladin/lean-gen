import LeanGen.VerifiedCCde.Preservation.Convert

/-! Raw-word contracts at the C runtime boundary. Equality is on decoded Lean
values, including when a floating-point operation normalizes a NaN payload. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

variable {w : World} {f : Store} {a : Expr} {k : Cde.Scalar} {x : k.denote}

theorem ScalarValue.argument (target : LP64 w) (h : ScalarValue w f a k x) :
    ∃ v : UInt64, Word w f (cast word a) v.toBitVec ∧ Runtime.decode k v = x := by
  obtain ⟨bits, val, rfl⟩ := h
  refine ⟨.ofBitVec (bits.setWidth 64), val.extend target, ?_⟩
  change k.ofBits (bits.setWidth 64).toNat = _
  rw [BitVec.toNat_setWidth_of_le k.width_bounds.2]

theorem decode_narrow (k : Cde.Scalar) (v : UInt64) :
    k.ofBits (v.toBitVec.setWidth k.width).toNat = Runtime.decode k v := by
  unfold Runtime.decode
  rw [BitVec.toNat_setWidth]
  cases k with
  | int i =>
    apply Cde.IntType.toBitVec_inj.mp
    rw [Cde.IntType.toBitVec_ofBits, Cde.IntType.toBitVec_ofBits]
    apply BitVec.eq_of_toNat_eq
    change (v.toNat % 2 ^ i.width) % 2 ^ i.width = v.toNat % 2 ^ i.width
    rw [Nat.mod_mod]
  | f32 =>
    apply congrArg Float32.ofBits
    apply UInt32.toNat_inj.mp
    change (v.toNat % 2 ^ 32) % 2 ^ 32 = v.toNat % 2 ^ 32
    rw [Nat.mod_mod]
  | f64 =>
    rw [Nat.mod_eq_of_lt (show v.toBitVec.toNat < 2 ^ Cde.Scalar.f64.width from v.toBitVec.isLt)]
    rfl

theorem Word.result (target : LP64 w) {v : UInt64} (h : Word w f a v.toBitVec)
    (out : Runtime.decode k v = x) : ScalarValue w f (cast (scalar k) a) k x :=
  ⟨_, h.narrow target k, (decode_narrow k v).trans out⟩

theorem Word.flag (target : LP64 w) {v : UInt64} (h : Word w f a v.toBitVec)
    {p : Bool} (out : v = if p then 1 else 0) : Flag w f (cast VerifiedCCde.flag a) p := by
  unfold cast
  rw [h.type]
  refine ⟨rfl, ?_⟩
  refine Computes.cast h.val (by rw [h.type]; rfl) (j := .int) rfl ?_
  rw [show w.program.target = .x86_64_linux from target, out]
  cases p <;> rfl

theorem ScalarValue.negFloat [floating : Cde.IsFloat k] (target : LP64 w)
    (h : ScalarValue w f a k x) :
    ScalarValue w f (cast (scalar k) (arith .bitXor a (VerifiedCCde.literal (2 ^ (k.width - 1))))) k
      ((Semantics.scalarNum k).neg x) := by
  obtain ⟨v, bits, rfl⟩ := h
  have fit : 2 ^ (k.width - 1) < 2 ^ 64 := by cases floating <;> decide
  have mask : Word w f (cast word (VerifiedCCde.literal (2 ^ (k.width - 1))))
      (BitVec.ofNat 64 (2 ^ (k.width - 1))) := Word.literal fit
  have result := Word.combine WordOp.xor (bits.extend target) mask
  refine ⟨_, result.narrow target k, ?_⟩
  rw [BitVec.setWidth_xor, BitVec.setWidth_setWidth_of_le _ k.width_bounds.2, BitVec.setWidth_eq]
  cases floating with
  | f32 =>
    have round (b : BitVec Cde.Scalar.f32.width) :
        Cde.Scalar.f32.ofBits b.toNat = Float32.ofBits (UInt32.ofBitVec b) := by
      change Float32.ofBits (UInt32.ofBitVec (BitVec.ofNat 32 b.toNat)) = _
      rw [BitVec.ofNat_toNat]
      exact congrArg (fun x => Float32.ofBits (UInt32.ofBitVec x)) (BitVec.setWidth_eq b)
    rw [round, round]
    exact Cde.ofBits_neg_f32 (.ofBitVec v)
  | f64 =>
    have round (b : BitVec Cde.Scalar.f64.width) :
        Cde.Scalar.f64.ofBits b.toNat = Float.ofBits (UInt64.ofBitVec b) := by
      change Float.ofBits (UInt64.ofBitVec (BitVec.ofNat 64 b.toNat)) = _
      rw [BitVec.ofNat_toNat]
      exact congrArg (fun x => Float.ofBits (UInt64.ofBitVec x)) (BitVec.setWidth_eq b)
    rw [round, round]
    exact Cde.ofBits_neg_f64 (.ofBitVec v)

def abi (x : UInt64) : AbiVal := .mk 64 x.toBitVec

theorem cast_response (src dst : Cde.Scalar) (x : UInt64) :
    ∃ v, response "lean_gen_cast"
      [abi (Runtime.scalarTag src).toUInt64, abi (Runtime.scalarTag dst).toUInt64, abi x] =
        some (.extRet (some (abi v)) []) ∧
      Runtime.decode dst v = src.convert dst (Runtime.decode src x) :=
  ⟨_, rfl, Runtime.cast_correct src dst x⟩

theorem float_response (k : Cde.Scalar) [floating : Cde.IsFloat k] (op : Runtime.FloatOp)
    (x y : UInt64) :
    ∃ v, response (if k.width == 32 then "lean_gen_f32" else "lean_gen_f64")
      [abi op.tag.toUInt64, abi x, abi y] = some (.extRet (some (abi v)) []) ∧
      op.matches k x y v := by
  cases floating with
  | f32 => exact ⟨_, rfl, Runtime.f32_correct op x y⟩
  | f64 => exact ⟨_, rfl, Runtime.f64_correct op x y⟩

end LeanGen.VerifiedCCde.Preservation
