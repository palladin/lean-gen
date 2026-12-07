import LeanGen.Examples.Memory.Kernel
import LeanGen.CdeTop.Kernel

set_option autoImplicit false

namespace LeanGen.Examples.Procedures

open scoped LeanGen.Cde

abbrev Unary (C : CdeTop) := CdeTop.Ref C [.base .u64] .u64

namespace Kernel

def square : CdeTop.Kernel [.base .u64] .u64 := .of fun C =>
  C.argBase "x" fun x =>
    C.procBody <| cde { return x * x }

def squarePlusOne (C : CdeTop) (square : Unary C) : C.Proc [.base .u64] .u64 :=
  C.argBase "x" fun x =>
    C.procBody <| cde { return square x + 1 }

def sumOfSquares (C : CdeTop) (square : Unary C) : C.Proc [.array .u64] .u64 :=
  C.argArray "xs" fun xs =>
    C.procBody <| cde {
      let mut sum : .u64 := 0
      for x in xs do
        sum += square x
      return sum
    }

end Kernel

structure Exports (C : CdeTop) where
  square : Unary C
  squarePlusOne : Unary C
  sumOfSquares : CdeTop.Ref C [.array .u64] .u64
  retarget : CdeTop.Ref C [.base .u32, .base .u32] .u64

instance (C : CdeTop) : CdeTop.CheckExport C (Exports C) where
  check scope e := CdeTop.CheckExport.check (C := C) scope
    (e.square, e.squarePlusOne, e.sumOfSquares, e.retarget)

/-- The arithmetic procedure pair used by the linked loop and the IR correctness proofs. -/
def squareProcedures (C : CdeTop) : C.Module (Unary C × Unary C) := do
  let square ← Kernel.square.define "square" C
  let plus ← C.define "square_plus_one" (Kernel.squarePlusOne C square)
  return (square, plus)

/-- Both callers receive the same typed reference to the single definition of square. -/
def procedures (C : CdeTop) : C.Module (Exports C) := do
  let (square, squarePlusOne) ← squareProcedures C
  let sumOfSquares ← C.define "sum_of_squares" (Kernel.sumOfSquares C square)
  let retarget ← C.define "retarget" (Memory.Kernel.retargetProc C)
  return { square, squarePlusOne, sumOfSquares, retarget }

end LeanGen.Examples.Procedures
