import LeanGen.Examples.Memory.Correctness
import LeanGen.Examples.MixedScalars.Correctness
import LeanGen.Examples.Strymonas

namespace LeanGen.Examples

/-- Standalone C definitions for the runnable example suite. -/
def renderKernels : Array String :=
  Strymonas.renderKernels ++ #[
    CCde.renderArrays .i16 .f32 .u64 "sum_levels" (MixedScalars.Kernel.sumLevels CCde.backend),
    CCde.renderMatrix .u64 .u64 .dynamic "matrix_at" (Memory.Kernel.matrixAt CCde.backend),
    CCde.renderMatrix .u64 .u64 (.fixed 2 3) "matrix_at_2x3" (Memory.Kernel.matrixAt CCde.backend),
    CCde.renderIndexedArray .u64 .u64 "inline_at" (Memory.Kernel.inlineEntry CCde.backend),
    CCde.renderIndexedArrays (.scalar .u64) .index .u64 "ragged_at" (Memory.Kernel.raggedEntry CCde.backend),
    CCde.renderArray .u32 .u64 "retarget" (Memory.Kernel.retargetEntry CCde.backend)]

end LeanGen.Examples
