import LeanGenX64.Preservation.Arithmetic
import LeanGenX64.Preservation.Compare

/-! Agreement for signed, unsigned, and floating-point comparisons. -/

set_option autoImplicit false
namespace LeanGen.X64
namespace Preservation

open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)
open X64Cde (kernelOperations operand expressionAction statementAction resultAction)

variable {env : Dim.Env} {R S : Relation env} {g : World} {s u z : BuildState} {w : Words}
    {σ : Region} {t : Ty} {d : MachineData}

variable {k : Cde.Scalar} {a x : (Semantics.kernelOperations env).Exp σ (.scalar k)}
    {b y : kernelOperations.Exp σ (.scalar k)}

private def code (k : Cde.Scalar) (u s : Native.Comparison) (op : Runtime.FloatOp)
    (i j : Slot) : Build Slot :=
  if k.intType?.isSome then Build.cmp (.scalar k) (if k.intType?.any (·.isSigned) then s else u) i j
  else Build.fp k op i j

private theorem comparison
    {e : (Semantics.kernelOperations env).Exp σ .bool} {v : kernelOperations.Exp σ .bool}
    (un si : Native.Comparison) (op : Runtime.FloatOp)
    (fn : (k : Cde.Scalar) → k.denote → k.denote → Bool)
    (ints : ∀ i, Comparison i (if i.isSigned then si else un) (fn (.int i)))
    (floats : ∀ k x y z, op.matches k x y z →
      z = bit (fn k (Runtime.decode k x) (Runtime.decode k y)))
    (da : Derives R (.exp σ (.scalar k)) a b) (dx : Derives R (.exp σ (.scalar k)) x y)
    (left : Expression R a b) (right : Expression R x y)
    (sem : ∀ st, e st = do return fn k (← a st) (← x st))
    (build : expressionAction v = do code k un si op (← expressionAction b) (← expressionAction y)) :
    Expression R e v := by
  refine Expression.binary da dx left right (fn k) (code k un si op) sem build ?_ ?_
  · intro i j
    unfold code
    split
    · exact Forward.cmp ..
    · exact Forward.fp ..
  · intro g s w i j l r d t ctx va vb a' b'
    cases k with
    | int k =>
      exact ⟨_, ints k a' b', produces_cmp (.scalar (.int k)) (if k.isSigned then si else un)
        ctx va.2.2 vb.2.2⟩
    | f32 =>
      obtain ⟨_,rfl⟩ := a'
      obtain ⟨_,rfl⟩ := b'
      exact ⟨_, floats _ _ _ _ (Runtime.f32_correct op l r), f32_exec ctx va.2.2 vb.2.2 op⟩
    | f64 =>
      obtain ⟨_,rfl⟩ := a'
      obtain ⟨_,rfl⟩ := b'
      exact ⟨_, floats _ _ _ _ (Runtime.f64_correct op l r), f64_exec ctx va.2.2 vb.2.2 op⟩

theorem Expression.equal (da : Derives R (.exp σ (.scalar k)) a b)
    (dx : Derives R (.exp σ (.scalar k)) x y) (left : Expression R a b) (right : Expression R x y) :
    Expression R ((Semantics.kernelOperations env).equal a x) (kernelOperations.equal b y) :=
  comparison (e := (Semantics.kernelOperations env).equal a x) (v := kernelOperations.equal b y)
    .eq .eq .eq (fun k => (Semantics.scalarNum k).equal) (fun i => by rw [ite_self]; exact int_equal i)
    (fun _ _ _ _ h => h) da dx left right (fun _ => rfl) (by cases k with | int i => cases i <;> rfl | _ => rfl)

theorem Expression.lt (da : Derives R (.exp σ (.scalar k)) a b)
    (dx : Derives R (.exp σ (.scalar k)) x y) (left : Expression R a b) (right : Expression R x y) :
    Expression R ((Semantics.kernelOperations env).lt a x) (kernelOperations.lt b y) :=
  comparison (e := (Semantics.kernelOperations env).lt a x) (v := kernelOperations.lt b y)
    .below .lt .lt (fun k => (Semantics.scalarNum k).lt) (fun i => int_order i false)
    (fun _ _ _ _ h => h) da dx left right (fun _ => rfl) (by cases k with | int i => cases i <;> rfl | _ => rfl)

theorem Expression.gt (da : Derives R (.exp σ (.scalar k)) a b)
    (dx : Derives R (.exp σ (.scalar k)) x y) (left : Expression R a b) (right : Expression R x y) :
    Expression R ((Semantics.kernelOperations env).gt a x) (kernelOperations.gt b y) :=
  comparison (e := (Semantics.kernelOperations env).gt a x) (v := kernelOperations.gt b y)
    .above .gt .gt (fun k => (Semantics.scalarNum k).gt) (fun i => by
      have flip : (Semantics.scalarNum (.int i)).gt =
          fun x y => (Semantics.scalarNum (.int i)).lt y x := by cases i <;> rfl
      rw [flip]
      intro _ _ _ _ _ _ hx hy
      exact int_order i true hx hy)
    (fun _ _ _ _ h => h) da dx left right (fun _ => rfl) (by cases k with | int i => cases i <;> rfl | _ => rfl)

end Preservation
end LeanGen.X64
