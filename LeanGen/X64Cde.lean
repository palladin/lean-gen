import LeanGen.Kraken.X64.Build

/-! The x86-64 interpretation of Cde and CdeTop. -/

set_option autoImplicit false

namespace LeanGen.X64Cde
open X64 (generator)

abbrev backend := generator.backend
abbrev top := generator.top
abbrev Exp := backend.Exp
abbrev Stm := backend.Stm
abbrev Proc (ps : List CdeTop.Param) (r : Cde.Scalar) (writable : Option Cde.Scalar := none) :=
  generator.Proc ps r writable
abbrev ArrayArg := generator.ArrayArg
abbrev IndexedArraysKernel := generator.IndexedArraysKernel
export Native.Generator (MatrixShape MatrixKernel)

abbrev compileArray := generator.compileArray
abbrev compileIndexedArray (element result : Cde.Scalar) {count : Nat} :=
  generator.compileIndexedArray element result (count := count)
abbrev compileMatrix := generator.compileMatrix
abbrev compileArrays := generator.compileArrays
abbrev compileIndexedArrays {α β : Cde.Ty} [Cde.IsBase α] [Cde.IsBase β]
    {result : Cde.Scalar} {count : Nat} :=
  generator.compileIndexedArrays (α := α) (β := β) (result := result) (count := count)
abbrev compilePair {α : Cde.Ty} [Cde.IsBase α] := generator.compilePair (α := α)
abbrev compileKernel {ps : List CdeTop.Param} {r : Cde.Scalar} (name : String)
    (p : CdeTop.Kernel ps r) : Except String X64.Module :=
  generator.compileKernel name p
abbrev compileModule {α : Type} (m : top.Module α) [CdeTop.CheckExport top α] :
    Except String X64.Module := generator.compileModule m
abbrev compileProc {ps : List CdeTop.Param} {r : Cde.Scalar} {w : Option Cde.Scalar}
    (name : String) (p : Proc ps r w) : Except String X64.Function :=
  generator.compileProc name p
abbrev compileMutArray {k r : Cde.Scalar} (name : String) (p : CdeTop.MutArrayKernel k r) :
    Except String X64.Function := generator.compileMutArray name p
abbrev moduleEntry {ps : List CdeTop.Param} {r : Cde.Scalar} :=
  generator.moduleEntry (ps := ps) (r := r)

end LeanGen.X64Cde
