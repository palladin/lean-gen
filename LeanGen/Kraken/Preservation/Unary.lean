import LeanGen.Kraken.Preservation.Order
import LeanGen.Kraken.WordArithmetic

/-! Negation, bitwise operations, integer remainder, and floating-point math. -/

set_option autoImplicit false
namespace LeanGen.AArch64
namespace Preservation

open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)
open AArch64Cde (kernelOperations operand expressionAction statementAction resultAction)

variable {env : Dim.Env} {R S : Relation env} {g : World} {s u z : BuildState} {w : Words}
    {σ : Region} {t : Ty} {d : MachineData}

theorem binResult_nat (k : Cde.Scalar) (op : Build.Binary) (x y : UInt64) :
    (binResult (.scalar k) op x y).toNat =
      (binary k.width op x.toBitVec y.toBitVec).toNat % 2 ^ k.width := by
  obtain ⟨pos, le⟩ := k.width_bounds
  change (binResult (.scalar k) op x y).toBitVec.toNat = _
  simp only [binResult, nativeWidth, narrow_eq pos le, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide)))
    (Nat.pow_le_pow_right (by decide) le))

private theorem float32_neg (x : UInt64) (bound : x.toNat < 2 ^ 32) :
    Raw env g .f32 (-(Runtime.decode .f32 x))
      (binResult (.scalar .f32) .xor x (2^31 : Nat).toUInt64) := by
  have eq := binResult_nat .f32 .xor x (2^31 : Nat).toUInt64
  rw [binary, BitVec.toNat_xor] at eq
  change _ = (x.toNat ^^^ 2^31) % 2^32 at eq
  have fit := Nat.xor_lt_two_pow bound (by decide : 2 ^ 31 < 2 ^ 32)
  rw [Nat.mod_eq_of_lt fit] at eq
  refine ⟨⟨by decide, eq.symm ▸ fit⟩, ?_⟩
  rw [Runtime.decode, eq]
  change Float32.ofBits _ = -Float32.ofBits x.toNat.toUInt32
  rw [← Cde.ofBits_neg_f32]
  exact congrArg Float32.ofBits (UInt32.toBitVec_inj.mp BitVec.ofNat_xor)

private theorem float64_neg (x : UInt64) :
    Raw env g .f64 (-(Runtime.decode .f64 x))
      (binResult (.scalar .f64) .xor x (2^63 : Nat).toUInt64) := by
  have eq := binResult_nat .f64 .xor x (2^63 : Nat).toUInt64
  rw [binary, BitVec.toNat_xor] at eq
  change _ = (x.toNat ^^^ 2^63) % 2^64 at eq
  have fit := Nat.xor_lt_two_pow (show x.toNat < 2^64 from x.toNat_lt_size) (by decide : 2 ^ 63 < 2 ^ 64)
  rw [Nat.mod_eq_of_lt fit] at eq
  refine ⟨f64_range _, ?_⟩
  rw [Runtime.decode, eq]
  change Float.ofBits _ = -Float.ofBits x.toNat.toUInt64
  rw [← Cde.ofBits_neg_f64]
  exact congrArg Float.ofBits (UInt64.toBitVec_inj.mp BitVec.ofNat_xor)

theorem Expression.neg {k : Cde.Scalar}
    {a : (Semantics.kernelOperations env).Exp σ (.scalar k)} {b : kernelOperations.Exp σ (.scalar k)}
    (da : Derives R (.exp σ (.scalar k)) a b) (e : Expression R a b) :
    Expression R ((Semantics.kernelOperations env).neg a) (kernelOperations.neg b) := by
  refine Expression.unary da e (Semantics.scalarNum k).neg (fun v =>
    if k.intType?.isSome then Build.bin (.scalar k) .sub (.literal 0) v
    else Build.bin (.scalar k) .xor v (.literal (2 ^ (k.width-1)))) (fun _ => rfl) rfl ?_ ?_
  · intro v; split <;> exact Forward.bin ..
  · intro g s w i z x ctx input val
    cases k with
    | int k =>
      exact ⟨_, int_neg k val, produces_bin (.scalar (.int k)) .sub ctx (.lit (n := 0) (by decide)) input.2.2⟩
    | f32 =>
      obtain ⟨⟨_, limit⟩, rfl⟩ := val
      exact ⟨_, float32_neg z limit, produces_bin (.scalar .f32) .xor ctx input.2.2
        (.lit (n := 2 ^ 31) (by decide))⟩
    | f64 =>
      obtain ⟨_, rfl⟩ := val
      exact ⟨_, float64_neg z, produces_bin (.scalar .f64) .xor ctx input.2.2
        (.lit (n := 2 ^ 63) (by decide))⟩

private theorem int_bitwise {k : Cde.IntType} (op : Cde.BitOp k) :
    Arithmetic k (.ofBitOp op) (Semantics.bitwise op) := by
  intro env g x y a b hx hy
  have le : k.width ≤ 64 := (Cde.Scalar.int k).width_bounds.2
  rw [result_iff, int_iff.mp hx, int_iff.mp hy]
  cases op with
  | and | or | xor =>
    simp only [Native.Binary.ofBitOp, binary, BitVec.setWidth_and, BitVec.setWidth_or,
      BitVec.setWidth_xor, BitVec.setWidth_setWidth_of_le _ le, BitVec.setWidth_eq]
    cases k <;> rfl
  | shl | shr | sar =>
    simp only [Native.Binary.ofBitOp, binary, Cde.IntType.width, BitVec.setWidth_eq]
    rfl

theorem Expression.bitwise {k : Cde.IntType} {op : Cde.BitOp k}
    {a x : (Semantics.kernelOperations env).Exp σ (.scalar (.int k))}
    {b y : kernelOperations.Exp σ (.scalar (.int k))}
    (da : Derives R (.exp σ (.scalar (.int k))) a b) (dx : Derives R (.exp σ (.scalar (.int k))) x y)
    (left : Expression R a b) (right : Expression R x y) :
    Expression R ((Semantics.kernelOperations env).bitwise op a x) (kernelOperations.bitwise op b y) := by
  refine Expression.binary da dx left right (Semantics.bitwise op)
    (Build.bin (.scalar (.int k)) (.ofBitOp op)) (fun _ => rfl) rfl (fun _ _ => Forward.bin ..) ?_
  intro g s w i j l r d t ctx va vb a' b'
  exact ⟨_, int_bitwise op a' b', produces_bin _ _ ctx va.2.2 vb.2.2⟩

private theorem srem_eq (x y : BitVec 64) : x - divS x y * y = x.srem y := by
  have q : divS x y = BitVec.ofInt 64 (x.toInt.tdiv y.toInt) := by
    apply BitVec.eq_of_toInt_eq
    rw [divS_eq, BitVec.toInt_sdiv, BitVec.toInt_ofInt]
  rw [← BitVec.ofInt_toInt (x := x.srem y), BitVec.toInt_srem, Int.tmod_def, Int.mul_comm,
    Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_mul,
    BitVec.ofInt_toInt, BitVec.ofInt_toInt, q, BitVec.sub_eq_add_neg]

private theorem int_mod (k : Cde.IntType) :
    Arithmetic k (if k.isSigned then .srem else .urem) (Semantics.intMod k) := by
  intro env g x y a b hx hy
  have pos : 0 < k.width := (Cde.Scalar.int k).width_bounds.1
  have le : k.width ≤ 64 := (Cde.Scalar.int k).width_bounds.2
  rw [result_iff, int_iff.mp hx, int_iff.mp hy]
  split
  · rw [binary, srem_eq, extend_eq pos le, extend_eq pos le,
      BitVec.setWidth_setWidth_of_le _ le, BitVec.setWidth_setWidth_of_le _ le,
      BitVec.setWidth_eq, BitVec.setWidth_eq, Native.signed_rem le]
    cases k <;> first | rfl | contradiction
  · rw [binary, urem_eq, Native.unsigned_rem le]
    cases k <;> first | rfl | contradiction

theorem Expression.mod {k : Cde.IntType}
    {a x : (Semantics.kernelOperations env).Exp σ (.scalar (.int k))}
    {b y : kernelOperations.Exp σ (.scalar (.int k))}
    (da : Derives R (.exp σ (.scalar (.int k))) a b) (dx : Derives R (.exp σ (.scalar (.int k))) x y)
    (left : Expression R a b) (right : Expression R x y) :
    Expression R ((Semantics.kernelOperations env).mod a x) (kernelOperations.mod b y) := by
  refine Expression.binary da dx left right (Semantics.intMod k)
    (Build.bin (.scalar (.int k)) (if k.isSigned then .srem else .urem))
    (fun _ => rfl) rfl (fun _ _ => Forward.bin ..) ?_
  intro g s w i j l r d t ctx va vb a' b'
  exact ⟨_, int_mod k a' b', produces_bin _ _ ctx va.2.2 vb.2.2⟩

theorem Expression.math {k : Cde.Scalar} [h : Cde.IsFloat k] {op : Cde.MathOp}
    {a x : (Semantics.kernelOperations env).Exp σ (.scalar k)}
    {b y : kernelOperations.Exp σ (.scalar k)}
    (da : Derives R (.exp σ (.scalar k)) a b) (dx : Derives R (.exp σ (.scalar k)) x y)
    (left : Expression R a b) (right : Expression R x y) :
    Expression R ((Semantics.kernelOperations env).math op a x) (kernelOperations.math op b y) := by
  refine Expression.binary da dx left right (op.eval k) (Build.fp k (.math op))
    (fun _ => rfl) rfl (fun _ _ => Forward.fp ..) ?_
  intro g s w i j l r d t ctx va vb a' b'
  obtain ⟨_, rfl⟩ := a'
  obtain ⟨_, rfl⟩ := b'
  cases h with
  | f32 => exact ⟨_, ⟨f32_range (.math op) l r, Runtime.f32_correct (.math op) l r⟩,
      f32_exec ctx va.2.2 vb.2.2 (.math op)⟩
  | f64 => exact ⟨_, ⟨f64_range _, Runtime.f64_correct (.math op) l r⟩,
      f64_exec ctx va.2.2 vb.2.2 (.math op)⟩

end Preservation
end LeanGen.AArch64
