import LeanGen.Examples.Memory.LLVM
import LeanGen.Examples.MixedScalars.Correctness
import LeanGen.Examples.Procedures.LLVM
import LeanGen.Examples.Strymonas
import LeanGen.Examples.Strymonas.Benchmarks.LLVM

namespace LeanGen.Examples

private def bufferKernels : Array (Except String LLVM.Function) :=
  #[
    LLVMCde.compileMutArray "square_in_place" Memory.Kernel.squareInPlace,
    LLVMCde.compileArrays .i16 .f32 .u64 "sum_levels" (MixedScalars.Kernel.sumLevels LLVMCde.backend),
    LLVMCde.compileMatrix .u64 .u64 .dynamic "matrix_at" (Memory.Kernel.matrixAt LLVMCde.backend),
    LLVMCde.compileMatrix .u64 .u64 (.fixed 2 3) "matrix_at_2x3" (Memory.Kernel.matrixAt LLVMCde.backend),
    LLVMCde.compileIndexedArray .u64 .u64 "inline_at" (Memory.Kernel.inlineEntry LLVMCde.backend),
    LLVMCde.compileIndexedArrays "ragged_at" (Memory.Kernel.raggedEntry LLVMCde.backend)]

/-- All standalone kernels and named procedures in one evaluable program. -/
def compileModule : Except String LLVM.Program := do
  let examples ← Strymonas.compileModule
  let buffers ← bufferKernels.mapM id
  return examples ++ buffers ++ (← LLVMCde.compileModule (Procedures.procedures LLVMCde.top))

def renderModule : IO String := do (← IO.ofExcept compileModule).toLLVM

end LeanGen.Examples
