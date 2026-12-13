import LeanGenTests.Fixtures.Procedures.Kernel
import LeanGenTests.Fixtures.Procedures.Spec
import LeanGenTests.Fixtures.Memory.Correctness
import LeanGenTests.Fixtures.SumOfSquares.Correctness
import LeanGen.Semantics.Proc

set_option autoImplicit false

namespace LeanGenTests.Fixtures.Procedures
open LeanGen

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
    exact SumOfSquares.sumOfSquares64_correct xs

theorem retarget_correct (a b : UInt32) :
    (exports.map fun f => (f.retarget.symbol a b).map Memory.unpack) =
      .ok (.ok (Memory.Spec.retarget a b)) := by
  with_unfolding_all exact congrArg Except.ok (Memory.retarget_correct a b)

/-- Seventeen candidates suffice to collect the first ten matches. -/
theorem filteredSquares_prefix (tail : List Nat) :
    Spec.selectSquares (Spec.squarePrefix ++ tail) = Spec.selectSquares Spec.squarePrefix := by
  unfold Spec.selectSquares
  rw [List.filter_append, List.take_append_of_le_length (by decide)]

theorem filteredSquares_correct :
    Semantics.evalKernel Kernel.filteredSquares () = .ok Spec.filteredSquares := by cbv

theorem pairedCursors_correct :
    Semantics.evalKernel Kernel.pairedCursors () = .ok Spec.pairedCursors := by cbv

example : Spec.filteredSquares = 853 := by decide
example : Spec.pairedCursors = 24 := by decide

end LeanGenTests.Fixtures.Procedures
