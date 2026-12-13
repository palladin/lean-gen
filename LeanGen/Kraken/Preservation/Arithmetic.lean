import LeanGen.Kraken.Preservation.Selection
import LeanGen.Kraken.Preservation.Invoke

/-! Strict arithmetic over all integer widths and both floating-point formats. -/

set_option autoImplicit false
namespace LeanGen.AArch64
namespace Preservation

open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)
open AArch64Cde (kernelOperations operand expressionAction statementAction resultAction)

variable {env : Dim.Env} {R S : Relation env} {g : World} {s u z : BuildState} {w : Words}
    {σ : Region} {t : Ty} {d : MachineData}

variable {k : Cde.Scalar} {a x : (Semantics.kernelOperations env).Exp σ (.scalar k)}
    {b y : kernelOperations.Exp σ (.scalar k)}

private theorem arithmetic
    {e : (Semantics.kernelOperations env).Exp σ (.scalar k)} {v : kernelOperations.Exp σ (.scalar k)}
    (op : Cde.Scalar → Build.Binary) (fp : Runtime.FloatOp)
    (fn : (k : Cde.Scalar) → k.denote → k.denote → k.denote)
    (ints : ∀ i, Arithmetic i (op (.int i)) (fn (.int i)))
    (floats : ∀ k x y z, fp.matches k x y z →
      Runtime.decode k z = fn k (Runtime.decode k x) (Runtime.decode k y))
    (da : Derives R (.exp σ (.scalar k)) a b) (dx : Derives R (.exp σ (.scalar k)) x y)
    (left : Expression R a b) (right : Expression R x y)
    (sem : ∀ st, e st = do return fn k (← a st) (← x st))
    (code : expressionAction v = do
      let i ← expressionAction b
      let j ← expressionAction y
      if k.intType?.isSome then Build.bin (.scalar k) (op k) i j else Build.fp k fp i j) :
    Expression R e v := by
  refine Expression.binary da dx left right (fn k) (fun i j =>
    if k.intType?.isSome then Build.bin (.scalar k) (op k) i j else Build.fp k fp i j)
    sem code ?_ ?_
  · intro i j
    split
    · exact Forward.bin ..
    · exact Forward.fp ..
  · intro g s w i j l r d t ctx va vb a' b'
    cases k with
    | int k =>
      exact ⟨_, ints k a' b', produces_bin (.scalar (.int k)) (op (.int k)) ctx va.2.2 vb.2.2⟩
    | f32 =>
      obtain ⟨_,rfl⟩ := a'
      obtain ⟨_,rfl⟩ := b'
      exact ⟨_, ⟨f32_range fp l r, floats _ _ _ _ (Runtime.f32_correct fp l r)⟩,
        f32_exec ctx va.2.2 vb.2.2 fp⟩
    | f64 =>
      obtain ⟨_,rfl⟩ := a'
      obtain ⟨_,rfl⟩ := b'
      exact ⟨_, ⟨f64_range _, floats _ _ _ _ (Runtime.f64_correct fp l r)⟩,
        f64_exec ctx va.2.2 vb.2.2 fp⟩

theorem Expression.add (da : Derives R (.exp σ (.scalar k)) a b)
    (dx : Derives R (.exp σ (.scalar k)) x y) (left : Expression R a b) (right : Expression R x y) :
    Expression R ((Semantics.kernelOperations env).add a x) (kernelOperations.add b y) :=
  arithmetic (fun _ => .add) .add
    (fun k => (Semantics.scalarNum k).add) int_add (fun _ _ _ _ h => h) da dx left right
    (fun _ => rfl) rfl

theorem Expression.sub (da : Derives R (.exp σ (.scalar k)) a b)
    (dx : Derives R (.exp σ (.scalar k)) x y) (left : Expression R a b) (right : Expression R x y) :
    Expression R ((Semantics.kernelOperations env).sub a x) (kernelOperations.sub b y) :=
  arithmetic (fun _ => .sub) .sub
    (fun k => (Semantics.scalarNum k).sub) int_sub (fun _ _ _ _ h => h) da dx left right
    (fun _ => rfl) rfl

theorem Expression.mul (da : Derives R (.exp σ (.scalar k)) a b)
    (dx : Derives R (.exp σ (.scalar k)) x y) (left : Expression R a b) (right : Expression R x y) :
    Expression R ((Semantics.kernelOperations env).mul a x) (kernelOperations.mul b y) :=
  arithmetic (fun _ => .mul) .mul
    (fun k => (Semantics.scalarNum k).mul) int_mul (fun _ _ _ _ h => h) da dx left right
    (fun _ => rfl) rfl

private def nativeDiv (k : Cde.Scalar) : Build.Binary :=
  if k.intType?.any (·.isSigned) then .sdiv else .udiv

private def sourceDiv (k : Cde.Scalar) := (Semantics.scalarNum k).div

private theorem div_op (i : Cde.IntType) :
    Arithmetic i (nativeDiv (.int i)) (sourceDiv (.int i)) := by
  unfold nativeDiv sourceDiv
  rw [show (Cde.Scalar.int i).intType?.any (·.isSigned) = i.isSigned from rfl]
  exact int_div i

private theorem div_src (st : σ.denoteIn env) :
    (Semantics.kernelOperations env).div a x st =
      (do return sourceDiv k (← a st) (← x st)) := rfl

private theorem div_build :
    expressionAction (kernelOperations.div b y) = (do
      let i ← expressionAction b
      let j ← expressionAction y
      if k.intType?.isSome then
        Build.bin (.scalar k) (nativeDiv k) i j
      else Build.fp k .div i j) := rfl

private theorem div_match (k : Cde.Scalar) (x y z : UInt64)
    (h : Runtime.FloatOp.div.matches k x y z) :
    Runtime.decode k z = sourceDiv k (Runtime.decode k x) (Runtime.decode k y) := h

theorem Expression.div (da : Derives R (.exp σ (.scalar k)) a b)
    (dx : Derives R (.exp σ (.scalar k)) x y) (left : Expression R a b) (right : Expression R x y) :
    Expression R ((Semantics.kernelOperations env).div a x) (kernelOperations.div b y) :=
  arithmetic (e := (Semantics.kernelOperations env).div a x) (v := kernelOperations.div b y)
    nativeDiv .div sourceDiv
    div_op div_match da dx left right (div_src (a := a) (x := x)) (div_build (b := b) (y := y))

end Preservation
end LeanGen.AArch64
