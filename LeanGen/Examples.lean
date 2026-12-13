import LeanGen.Kraken.Target
import LeanGen.Examples.Memory.Kraken
import LeanGen.Examples.MixedScalars.Correctness
import LeanGen.Examples.Procedures.Correctness
import LeanGen.Examples.Procedures.Kraken
import LeanGen.Examples.Strymonas
import LeanGen.Examples.Strymonas.Benchmarks.Kraken

namespace LeanGen.Examples

private def bufferKernels (g : Native.Generator) : Array (Except String (Native.Function g.D)) :=
  #[
    g.compileMutArray "square_in_place" Memory.Kernel.squareInPlace,
    g.compileArrays .i16 .f32 .u64 "sum_levels" (MixedScalars.Kernel.sumLevels g.backend),
    g.compileMatrix .u64 .u64 .dynamic "matrix_at" (Memory.Kernel.matrixAt g.backend),
    g.compileMatrix .u64 .u64 (.fixed 2 3) "matrix_at_2x3" (Memory.Kernel.matrixAt g.backend),
    g.compileIndexedArray .u64 .u64 "inline_at" (Memory.Kernel.inlineEntry g.backend),
    g.compileIndexedArrays "ragged_at" (Memory.Kernel.raggedEntry g.backend)]

/-- All standalone kernels and named procedures in one evaluable program. -/
def compileModule (g : Native.Generator) : Except String (Native.Module g.D) := do
  let examples ← Strymonas.compileModule g
  let buffers ← (bufferKernels g).mapM id
  let particles ← g.compileKernel "particle_moment" Memory.Kernel.particleMomentProc
  return examples ++ buffers ++ particles ++ (← g.compileModule (Procedures.procedures g.top))

def renderModule : IO String := do
  let target ← IO.ofExcept NativeTarget.host
  target.render (← IO.ofExcept (compileModule target.compiler))

end LeanGen.Examples
