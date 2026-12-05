import LeanGen.Examples.MixedScalars.Correctness
import LeanGen.Examples.Strymonas

namespace LeanGen.Examples

/-- Standalone C definitions for the runnable example suite. -/
def renderKernels : Array String :=
  Strymonas.renderKernels.push <|
    CCde.renderArrays .i16 .f32 .u64 "sum_levels" (MixedScalars.Kernel.sumLevels CCde.backend)

end LeanGen.Examples
