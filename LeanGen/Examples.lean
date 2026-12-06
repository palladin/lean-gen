import LeanGen.Examples.Memory.Correctness
import LeanGen.Examples.MixedScalars.Correctness
import LeanGen.Examples.Procedures.Correctness
import LeanGen.Examples.Strymonas

namespace LeanGen.Examples

private def bufferKernels : Array String :=
  Strymonas.renderKernels ++ #[
    CCde.renderArrays .i16 .f32 .u64 "sum_levels" (MixedScalars.Kernel.sumLevels CCde.backend),
    CCde.renderMatrix .u64 .u64 .dynamic "matrix_at" (Memory.Kernel.matrixAt CCde.backend),
    CCde.renderMatrix .u64 .u64 (.fixed 2 3) "matrix_at_2x3" (Memory.Kernel.matrixAt CCde.backend),
    CCde.renderIndexedArray .u64 .u64 "inline_at" (Memory.Kernel.inlineEntry CCde.backend),
    CCde.renderIndexedArrays "ragged_at" (Memory.Kernel.raggedEntry CCde.backend)]

/-- Standalone kernels using the original array entry points. -/
def renderKernels : Array String :=
  bufferKernels.push (CCde.renderArray .u32 .u64 "retarget" (Memory.Kernel.retargetEntry CCde.backend))

/-- A translation unit containing the standalone kernels and the named procedure examples. -/
def renderModule : Except String String := do
  let functions ← CCde.ppModule (Procedures.procedures CCde.top)
  return CCde.preamble ++ (bufferKernels.push functions |>.toList |> String.intercalate "\n")

end LeanGen.Examples
