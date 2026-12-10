import LeanGen.Examples.Memory.Kernel
import LeanGen.CdeTop.KernelModule

set_option autoImplicit false

namespace LeanGen.Examples.Procedures

open scoped LeanGen.Cde

abbrev Unary (C : CdeTop) := CdeTop.Ref C [.base .u64] .u64

namespace Kernel

def square : CdeTop.Kernel [.base .u64] .u64 := .of fun C =>
  C.argBase "x" fun x =>
    C.procBody <| cde { return x * x }

private def plusBody (C : CdeTop.Operations) (square : C.Symbol [.base .u64] .u64) : C.Proc [.base .u64] .u64 :=
  C.argBase "x" fun x =>
    C.procBody <| cde { return C.call square x + 1 }

private def sumBody (C : CdeTop.Operations) (square : C.Symbol [.base .u64] .u64) : C.Proc [.array .u64] .u64 :=
  C.argArray "xs" fun xs =>
    C.procBody <| cde {
      let mut sum : .u64 := 0
      for x in xs do
        sum += C.call square x
      return sum
    }

def squarePlusOne (C : CdeTop) (square : Unary C) := plusBody C square.symbol

def sumOfSquares (C : CdeTop) (square : Unary C) := sumBody C square.symbol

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

def squareDecl : CdeTop.Prototype := ⟨"square", [.base .u64], .u64⟩
def plusDecl : CdeTop.Prototype := ⟨"square_plus_one", [.base .u64], .u64⟩
def sumDecl : CdeTop.Prototype := ⟨"sum_of_squares", [.array .u64], .u64⟩
def retargetDecl : CdeTop.Prototype := ⟨"retarget", [.base .u32, .base .u32], .u64⟩

abbrev ProcedureScope := [retargetDecl, sumDecl, plusDecl, squareDecl]

/-- Both callers use the one earlier definition of square. -/
def procedureModule : CdeTop.KernelModule ProcedureScope :=
  .define squareDecl (Kernel.square.openIn []) <|
  .define plusDecl (.of fun C earlier => Kernel.plusBody C (earlier .here)) <|
  .define sumDecl (.of fun C earlier => Kernel.sumBody C (earlier (.there .here))) <|
  .define retargetDecl (Memory.Kernel.retargetProc.openIn _) .done

def selectExports (C : CdeTop) (refs : CdeTop.References C ProcedureScope) : Exports C where
  square := refs (.there (.there (.there .here)))
  squarePlusOne := refs (.there (.there .here))
  sumOfSquares := refs (.there .here)
  retarget := refs .here

def procedures (C : CdeTop) : C.Module (Exports C) :=
  procedureModule.toModule C (selectExports C)

end LeanGen.Examples.Procedures
