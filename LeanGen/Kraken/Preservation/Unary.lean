import LeanGen.Kraken.Preservation.Order

/-! Bit operations, negation, and remainder by a constant. -/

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
  obtain ⟨pos, le⟩ := scalarWidth k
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

theorem Expression.logAnd {a x : (Semantics.kernelOperations env).Exp σ .u32}
    {b y : kernelOperations.Exp σ .u32}
    (da : Derives R (.exp σ .u32) a b) (dx : Derives R (.exp σ .u32) x y)
    (left : Expression R a b) (right : Expression R x y) :
    Expression R ((Semantics.kernelOperations env).logAnd a x) (kernelOperations.logAnd b y) := by
  refine Expression.binary da dx left right (· &&& ·) (Build.bin (.scalar .u32) .and)
    (fun _ => rfl) rfl (fun _ _ => Forward.bin ..) ?_
  intro g s w i j l r d t ctx va vb a' b'
  refine ⟨_, ?_, produces_bin _ _ ctx va.2.2 vb.2.2⟩
  have le : Cde.IntType.u32.width ≤ 64 := by decide
  rw [result_iff, Preservation.binary, BitVec.setWidth_and, int_iff.mp a', int_iff.mp b',
    BitVec.setWidth_setWidth_of_le _ le, BitVec.setWidth_setWidth_of_le _ le,
    BitVec.setWidth_eq, BitVec.setWidth_eq]
  rfl


theorem Expression.modConst {a : (Semantics.kernelOperations env).Exp σ .u32}
    {b : kernelOperations.Exp σ .u32} {d : UInt32} {hd : d ≠ 0}
    (da : Derives R (.exp σ .u32) a b) (e : Expression R a b) :
    Expression R ((Semantics.kernelOperations env).modConst a d hd)
      (kernelOperations.modConst b d hd) := by
  let act := fun i => Build.bin (.scalar .u32) .urem i (.literal d.toNat)
  have code : expressionAction (kernelOperations.modConst b d hd) = expressionAction b >>= act := by
    change (do
      Build.bin (.scalar .u32) .urem (← expressionAction b) (← Build.literal (.scalar .u32) d.toNat) : Build Slot) = _
    have fit : d.toNat < 2 ^ ((LeanGen.Native.NativeType.scalar .u32).bytes * 8) := d.toNat_lt_size
    simp [Build.literal, fit, act]
  refine Expression.unary da e (· % d) act (fun _ => rfl) code (fun _ => Forward.bin ..) ?_
  intro g s w i z x ctx input val
  have fit : d.toNat < 2 ^ 64 := Nat.lt_trans d.toNat_lt_size (by decide)
  refine ⟨_, ?_, produces_bin _ _ ctx input.2.2 (.lit fit)⟩
  have le : Cde.IntType.u32.width ≤ 64 := by decide
  rw [result_iff, Preservation.binary, urem_eq, BitVec.umod_def, int_iff.mp val,
    BitVec.toNat_setWidth, Nat.mod_eq_of_lt (BitVec.toNat_lt_twoPow_of_le le),
    Nat.toUInt64, UInt64.toBitVec_ofNat', BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit,
    BitVec.setWidth_ofNat_of_le le]
  change BitVec.ofNat 32 (x.toBitVec.toNat % d.toBitVec.toNat) = x.toBitVec % d.toBitVec
  exact BitVec.umod_def.symm

end Preservation
end LeanGen.AArch64
