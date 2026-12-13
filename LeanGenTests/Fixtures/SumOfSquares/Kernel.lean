import LeanGen.Cde.Notation
import LeanGen.CdeTop.Kernel

set_option autoImplicit false

namespace LeanGenTests.Fixtures.SumOfSquares.Kernel
open LeanGen

open scoped LeanGen.Cde

/-- Same-width reduction used by the scalar examples and the UInt64 walkthrough. -/
def sumOfSquares {k : Cde.Scalar} (C : Cde) {n}
    (input : C.Exp .empty (.array n (.scalar k))) : C.Stm .empty (.scalar k) :=
  cde {
    let mut sum : .scalar k := 0
    for x in input do
      sum += x * x
    return sum
  }

/-- A standalone procedure over an array of unsigned 64-bit words. -/
def sumOfSquaresProc : CdeTop.Kernel [.array .u64] .u64 := .of fun C =>
  C.argArray .read "xs" fun xs => C.procBody (sumOfSquares C xs)

end LeanGenTests.Fixtures.SumOfSquares.Kernel
