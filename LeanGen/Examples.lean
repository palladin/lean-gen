import LeanGen.Examples.Memory.Kraken
import LeanGen.Examples.MixedScalars.Correctness
import LeanGen.Examples.Procedures.Correctness
import LeanGen.Examples.Procedures.Kraken
import LeanGen.Examples.Strymonas
import LeanGen.Examples.Strymonas.Benchmarks.Kraken

namespace LeanGen.Examples

private def bufferKernels : Array (Except String AArch64.Function) :=
  #[
    KrakenCde.compileMutArray "square_in_place" Memory.Kernel.squareInPlace,
    KrakenCde.compileArrays .i16 .f32 .u64 "sum_levels" (MixedScalars.Kernel.sumLevels KrakenCde.backend),
    KrakenCde.compileMatrix .u64 .u64 .dynamic "matrix_at" (Memory.Kernel.matrixAt KrakenCde.backend),
    KrakenCde.compileMatrix .u64 .u64 (.fixed 2 3) "matrix_at_2x3" (Memory.Kernel.matrixAt KrakenCde.backend),
    KrakenCde.compileIndexedArray .u64 .u64 "inline_at" (Memory.Kernel.inlineEntry KrakenCde.backend),
    KrakenCde.compileIndexedArrays "ragged_at" (Memory.Kernel.raggedEntry KrakenCde.backend)]

/-- All standalone kernels and named procedures in one evaluable program. -/
def compileModule : Except String AArch64.Module := do
  let examples ← Strymonas.compileModule
  let buffers ← bufferKernels.mapM id
  return examples ++ buffers ++ (← KrakenCde.compileModule (Procedures.procedures KrakenCde.top))

def renderModule : IO String := do IO.ofExcept (← IO.ofExcept compileModule).render

end LeanGen.Examples
