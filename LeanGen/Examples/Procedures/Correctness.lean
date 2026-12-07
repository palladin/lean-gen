import LeanGen.Examples.Procedures.Kernel
import LeanGen.Examples.Procedures.Spec
import LeanGen.Examples.Memory.Correctness
import LeanGen.Examples.Strymonas.Benchmarks.Correctness
import LeanGen.Semantics.Proc

set_option autoImplicit false

namespace LeanGen.Examples.Procedures

/-- Interpret the same definitions and named calls as the native module. -/
def exports : Except String (Semantics.ModuleExports procedures) := Semantics.runModule procedures

theorem square_correct (x : UInt64) :
    (exports.map fun f => f.square.symbol x) = .ok (.ok (Spec.square x)) := by rfl'

theorem squarePlusOne_correct (x : UInt64) :
    (exports.map fun f => f.squarePlusOne.symbol x) = .ok (.ok (Spec.squarePlusOne x)) := by rfl'

theorem sumOfSquares_correct (xs : List UInt64) :
    (exports.map fun f => f.sumOfSquares.symbol xs.toArray) = .ok (.ok (Spec.sumOfSquares xs)) := by
  with_unfolding_all
    apply congrArg Except.ok
    change (if h : xs.toArray.size = xs.toArray.size then _ else _) = _
    rw [dite_eq_left rfl]
    exact Strymonas.Benchmarks.sumOfSquares64_correct xs

theorem retarget_correct (a b : UInt32) :
    (exports.map fun f => (f.retarget.symbol a b).map Memory.unpack) =
      .ok (.ok (Memory.Spec.retarget a b)) := by
  with_unfolding_all exact congrArg Except.ok (Memory.retarget_correct a b)

end LeanGen.Examples.Procedures
