import LeanGen.Kraken.Compiler
import LeanGenTests.Fixtures.SumOfSquares.Kraken
import LeanGenTests.Fixtures.MixedScalars.Correctness
import LeanGenTests.Fixtures.Memory.Kraken
import LeanGenTests.Fixtures.Procedures.Correctness
import LeanGenTests.Fixtures.Procedures.Kraken

/-! Kernels and proofs shared by the compiler and native differential tests. -/

set_option autoImplicit false

namespace LeanGenTests.Fixtures
open LeanGen

private def bufferKernels (g : Native.Generator) : Array (Except String (Native.Function g.D)) :=
  #[
    g.compileMutArray "square_in_place" Memory.Kernel.squareInPlace,
    g.compileArrays .i16 .f32 .u64 "sum_levels" (MixedScalars.Kernel.sumLevels g.backend),
    g.compileMatrix .u64 .u64 .dynamic "matrix_at" (Memory.Kernel.matrixAt g.backend),
    g.compileMatrix .u64 .u64 (.fixed 2 3) "matrix_at_2x3" (Memory.Kernel.matrixAt g.backend),
    g.compileIndexedArray .u64 .u64 "inline_at" (Memory.Kernel.inlineEntry g.backend),
    g.compileIndexedArrays "ragged_at" (Memory.Kernel.raggedEntry g.backend)]

/-- Counted loops with no arguments, shared by printer and native tests. -/
def nullaryLoops : Array (String × CdeTop.Kernel [] .u32 × UInt32) :=
  #[("filtered_squares", Procedures.Kernel.filteredSquares, Procedures.Spec.filteredSquares),
    ("paired_cursors", Procedures.Kernel.pairedCursors, Procedures.Spec.pairedCursors)]

/-- Compile the fixtures for the printer round trip. -/
def compileModule (g : Native.Generator) : Except String (Native.Module g.D) := do
  let squares ← g.compileKernel "sum_squares_u64" (SumOfSquares.Kernel.sumOfSquaresProc 0)
  let buffers ← (bufferKernels g).mapM id
  let particles ← g.compileKernel "particle_moment" Memory.Kernel.particleMomentProc
  let loops ← nullaryLoops.mapM fun (name, kernel, _) => g.compileKernel name kernel
  let linked ← g.compileModule (Procedures.procedures g.top)
  return squares ++ buffers ++ particles ++ loops.flatten ++ linked

end LeanGenTests.Fixtures
