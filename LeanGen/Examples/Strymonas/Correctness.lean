import LeanGen.Semantics
import LeanGen.Examples.Strymonas.Spec
import LeanGen.Examples.Strymonas.Kernel

set_option autoImplicit false

namespace LeanGen.Examples.Strymonas

/-- Any continuation of the square producer gives the same first ten matches. -/
theorem ex2_prefix (tail : List Nat) :
    ((Spec.ex1 17 ++ tail) |> Spec.selectSquares) = (Spec.ex1 17 |> Spec.selectSquares) := by
  unfold Spec.selectSquares
  rw [List.filter_append, List.take_append_of_le_length (by decide)]

theorem ex2_correct : (Kernel.ex2 Semantics.backend |> Semantics.execute) = some Spec.ex2 := by
  decide +kernel

theorem sameSt_correct :
    (Kernel.sameSt Semantics.backend |> Semantics.execute) = some Spec.sameSt := by decide +kernel

example : Spec.ex2 = 853 := by decide
example : Spec.sameSt = 24 := by decide

end LeanGen.Examples.Strymonas
