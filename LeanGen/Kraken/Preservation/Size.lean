import LeanGen.Kraken.Preservation.Cast

/-! Unsigned size operations and reconstruction of word-sized indices. -/

set_option autoImplicit false
namespace LeanGen.AArch64
namespace Preservation

open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)
open AArch64Cde (kernelOperations operand expressionAction statementAction resultAction)

variable {env : Dim.Env} {R S : Relation env} {g : World} {s u z : BuildState} {w : Words}
    {σ : Region} {t : Ty} {d : MachineData}

theorem size_bin (op : Build.Binary) (x y : UInt64) :
    (binResult .size op x y).toBitVec = binary 64 op x.toBitVec y.toBitVec := rfl

variable {a x : (Semantics.kernelOperations env).Exp σ .index} {b y : kernelOperations.Exp σ .index}

theorem Expression.indexDiv (da : Derives R (.exp σ .index) a b) (dx : Derives R (.exp σ .index) x y)
    (left : Expression R a b) (right : Expression R x y) :
    Expression R ((Semantics.kernelOperations env).sizeOps.div a x)
      (kernelOperations.sizeOps.div b y) := by
  refine Expression.binary da dx left right (· / ·) (Build.bin .size .udiv)
    (fun _ => rfl) rfl (fun _ _ => Forward.bin ..) ?_
  intro g s w i j l r d t ctx va vb a' b'
  change l.toNat = d at a'
  change r.toNat = t at b'
  subst d t
  refine ⟨_, ?_, produces_bin _ _ ctx va.2.2 vb.2.2⟩
  change (binResult _ _ _ _).toBitVec.toNat = _
  rw [size_bin, Preservation.binary, divU_eq, BitVec.toNat_udiv]
  rfl

theorem Expression.indexMod (da : Derives R (.exp σ .index) a b) (dx : Derives R (.exp σ .index) x y)
    (left : Expression R a b) (right : Expression R x y) :
    Expression R ((Semantics.kernelOperations env).sizeOps.mod a x)
      (kernelOperations.sizeOps.mod b y) := by
  refine Expression.binary da dx left right (· % ·) (Build.bin .size .urem)
    (fun _ => rfl) rfl (fun _ _ => Forward.bin ..) ?_
  intro g s w i j l r d t ctx va vb a' b'
  change l.toNat = d at a'
  change r.toNat = t at b'
  subst d t
  refine ⟨_, ?_, produces_bin _ _ ctx va.2.2 vb.2.2⟩
  change (binResult _ _ _ _).toBitVec.toNat = _
  rw [size_bin, Preservation.binary, urem_eq, BitVec.toNat_umod]
  rfl

theorem Expression.indexLt (da : Derives R (.exp σ .index) a b) (dx : Derives R (.exp σ .index) x y)
    (left : Expression R a b) (right : Expression R x y) :
    Expression R ((Semantics.kernelOperations env).sizeOps.lt a x)
      (kernelOperations.sizeOps.lt b y) := by
  refine Expression.binary da dx left right (fun i j => decide (i < j)) (Build.cmp .size .CC)
    (fun _ => rfl) rfl (fun _ _ => Forward.cmp ..) ?_
  intro g s w i j l r d t ctx va vb a' b'
  change l.toNat = d at a'
  change r.toNat = t at b'
  subst d t
  refine ⟨_, ?_, produces_cmp _ _ ctx va.2.2 vb.2.2⟩
  rw [cmp_cc]; rfl

theorem Expression.indexEq (da : Derives R (.exp σ .index) a b) (dx : Derives R (.exp σ .index) x y)
    (left : Expression R a b) (right : Expression R x y) :
    Expression R ((Semantics.kernelOperations env).sizeOps.equal a x)
      (kernelOperations.sizeOps.equal b y) := by
  refine Expression.binary da dx left right (· == ·) (Build.cmp .size .EQ)
    (fun _ => rfl) rfl (fun _ _ => Forward.cmp ..) ?_
  intro g s w i j l r d t ctx va vb a' b'
  change l.toNat = d at a'
  change r.toNat = t at b'
  subst d t
  refine ⟨_, ?_, produces_cmp _ _ ctx va.2.2 vb.2.2⟩
  rw [cmp_eq, decide_eq_decide.mpr UInt64.toNat_inj.symm,
    show (l.toNat == r.toNat) = decide (l.toNat = r.toNat) by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]]
  rfl

theorem Expression.toUInt64 (da : Derives R (.exp σ .index) a b) (e : Expression R a b) :
    Expression R ((Semantics.kernelOperations env).sizeOps.toUInt64 a)
      (kernelOperations.sizeOps.toUInt64 b) := by
  refine Expression.unary da e (fun x => x.toUInt64) pure (fun _ => rfl)
    (by simp; rfl) Forward.pure ?_
  intro g s w i z x ctx input val
  change z.toNat = x at val
  subst x
  refine ⟨z, ?_, input.pure⟩
  rw [int_iff]
  change z.toBitVec = z.toNat.toUInt64.toBitVec.setWidth 64
  simp

theorem Expression.ofByte {a : (Semantics.kernelOperations env).Exp σ .u8} {b : kernelOperations.Exp σ .u8}
    (da : Derives R (.exp σ .u8) a b) (e : Expression R a b) :
    Expression R ((Semantics.kernelOperations env).sizeOps.ofByte a)
      (kernelOperations.sizeOps.ofByte b) := by
  refine Expression.unary da e (fun x => x.toNat) pure (fun _ => rfl)
    (by simp; rfl) Forward.pure ?_
  intro g s w i z x ctx input val
  refine ⟨z, ?_, input.pure⟩
  change z.toBitVec.toNat = x.toNat
  rw [int_iff.mp val, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (BitVec.toNat_lt_twoPow_of_le (by decide))]
  rfl


end Preservation
end LeanGen.AArch64
