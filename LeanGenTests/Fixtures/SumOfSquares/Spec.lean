/-! The sum-of-squares walkthrough uses the same scalar type throughout the reduction. -/

set_option autoImplicit false

namespace LeanGenTests.Fixtures.SumOfSquares.Spec

def sumOfSquares {α : Type} [OfNat α 0] [Mul α] [Add α] (xs : List α) : α :=
  xs
    |>.map (fun x => x * x)
    |>.foldl (· + ·) 0

end LeanGenTests.Fixtures.SumOfSquares.Spec
