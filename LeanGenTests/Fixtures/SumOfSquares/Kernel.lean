import LeanGen.Cde.Notation
import LeanGen.CdeTop.Kernel

set_option autoImplicit false

namespace LeanGenTests.Fixtures.SumOfSquares.Kernel
open LeanGen

open scoped LeanGen.Cde

/-- Same-width reduction used by the scalar examples and the UInt64 walkthrough. -/
def sumOfSquaresFrom {k : Cde.Scalar} (C : Cde) (initial : k.denote) {n}
    (input : C.Exp .empty (.array n (.scalar k))) : C.Stm .empty (.scalar k) :=
  cde {
    let mut sum : .scalar k := C.lit initial
    for x in input do
      sum += x * x
    return sum
  }

def sumOfSquares {k : Cde.Scalar} (C : Cde) {n} (input : C.Exp .empty (.array n (.scalar k))) :
    C.Stm .empty (.scalar k) :=
  sumOfSquaresFrom C (k.ofNat 0) input

/-- A standalone procedure over an array of unsigned 64-bit words. -/
def sumOfSquaresProc (initial : UInt64) : CdeTop.Kernel [.array .u64] .u64 := .of fun C =>
  C.argArray .read "xs" fun xs => C.procBody (sumOfSquaresFrom C initial xs)

end LeanGenTests.Fixtures.SumOfSquares.Kernel
