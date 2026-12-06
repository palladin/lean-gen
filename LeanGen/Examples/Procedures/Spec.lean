import LeanGen.Examples.Strymonas.Benchmarks.Spec

set_option autoImplicit false

namespace LeanGen.Examples.Procedures.Spec

def square (x : UInt64) := x * x
def squarePlusOne (x : UInt64) := square x + 1

abbrev sumOfSquares : List UInt64 → UInt64 := Strymonas.Benchmarks.Spec.sumOfSquares

end LeanGen.Examples.Procedures.Spec
