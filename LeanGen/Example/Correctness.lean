import LeanGen.Semantics
import LeanGen.Example.Spec
import LeanGen.Example.Kernel

set_option autoImplicit false

namespace LeanGen.Example

variable {σ : Type}

private theorem loop_correct (input : List UInt32) (sum : UInt32) (outer : σ) :
    Semantics.backend.forArray input.toArray
      (fun x => Semantics.backend.addAssign
        { get := Prod.fst, set := fun value s => (value, s.2) }
        (Semantics.backend.mul x x)) (sum, outer) =
      some ((), (input.foldl (fun acc x => acc + x * x) sum, outer)) := by
  have h := Semantics.forArray_eq_foldl input.toArray
    (fun x => Semantics.backend.addAssign
      { get := Prod.fst, set := fun value s => (value, s.2) }
      (Semantics.backend.mul x x))
    (fun (s : UInt32 × σ) x => (s.1 + x * x, s.2))
    (by intro x s; rfl)
    (sum, outer)
  have hfold : ∀ (xs : List UInt32) (sum : UInt32),
      xs.foldl (fun (s : UInt32 × σ) x => (s.1 + x * x, s.2)) (sum, outer) =
      (xs.foldl (fun acc x => acc + x * x) sum, outer) := by
    intro xs
    induction xs with
    | nil => intro sum; rfl
    | cons x xs ih => intro sum; exact ih (sum + x * x)
  simpa only [List.foldl_toArray, hfold] using h

/-- The semantic kernel succeeds for every input and equals the high-level spec.
In particular, none of its indexed reads fail. Arithmetic is modular UInt32. -/
theorem kernel_correct (input : List UInt32) :
    Semantics.execute (kernel Semantics.backend input.toArray) = some (spec input) := by
  unfold Semantics.execute kernel
  rw [Semantics.withAccumulator_eq_some 0 _ () () _ (loop_correct input 0 ())]
  simp [spec, List.foldl_map]

example : spec [1, 2, 3] = 14 := by decide

end LeanGen.Example
