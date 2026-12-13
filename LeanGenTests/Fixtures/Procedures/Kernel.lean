import LeanGenTests.Fixtures.Memory.Kernel
import LeanGen.CdeTop.KernelModule

set_option autoImplicit false

namespace LeanGenTests.Fixtures.Procedures
open LeanGen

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
  C.argArray .read "xs" fun xs =>
    C.procBody <| cde {
      let mut sum : .u64 := 0
      for x in xs do
        sum += C.call square x
      return sum
    }

def squarePlusOne (C : CdeTop) (square : Unary C) := plusBody C square.symbol

def sumOfSquares (C : CdeTop) (square : Unary C) := sumBody C square.symbol

/-- Stop updating the accumulator once ten squares have passed the filter. -/
def filteredSquares : CdeTop.Kernel [] .u32 := .of fun C =>
  C.procBody <| cde {
    let mut next : .u32 := 1
    let mut kept : .u32 := 0
    let mut sum : .u32 := 0
    for _ in [:17] do
      unless kept == 10 do
        let square := next * next
        next += 1
        if square % 17 > 7 then
          kept += 1
          sum += square
    return sum
  }

/-- Snapshot the right cursor before incrementing it. Only a match advances the left cursor. -/
def pairedCursors : CdeTop.Kernel [] .u32 := .of fun C =>
  C.procBody <| cde {
    let mut left : .u32 := 1
    let mut right : .u32 := 1
    let mut sum : .u32 := 0
    for _ in [:10] do
      let x := right
      right += 1
      if x % 3 == 0 then
        sum += left + x
        left += 1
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

/-- The arithmetic procedure pair used by the linked loop and the Kraken proof. -/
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

end LeanGenTests.Fixtures.Procedures
