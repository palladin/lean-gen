import LeanGen.KrakenCde
import LeanGen.Examples.Strymonas.AmRadio.Spec
import LeanGen.Examples.Strymonas.Benchmarks.Correctness
import LeanGen.Examples.Strymonas.Correctness
import LeanGen.Examples.Strymonas.GnuRadioFm.Spec
import LeanGen.Examples.Strymonas.SlidingWindow.Spec
import LeanGen.Examples.Strymonas.StreamItFm.Spec

/-! Runnable kernels and ordinary Lean specifications for native differential tests. -/

set_option autoImplicit false

namespace LeanGen.Examples.Strymonas

universe u

structure Example (Input : Type) (Program : Type u) where
  name : String
  spec : Input → UInt32
  program : Program

def arrayExamples : Array (Example (List UInt32) (KrakenCde.ArrayArg 0 .u32 → KrakenCde.Stm .closed .u32)) :=
  let C := KrakenCde.backend
  #[⟨"sum_squares", Benchmarks.Spec.sumOfSquares, Benchmarks.Kernel.sumOfSquares C⟩,
    ⟨"sum", Benchmarks.Spec.sum, Benchmarks.Kernel.sum C⟩,
    ⟨"sum_squares_even", Benchmarks.Spec.sumOfSquaresEven, Benchmarks.Kernel.sumOfSquaresEven C⟩]

def closedExamples : Array (Example Unit (CdeTop.Kernel [] .u32)) := #[
  ⟨"ex2", fun _ => Spec.ex2, .of fun C => C.procBody (Kernel.ex2 C.toCde)⟩,
  ⟨"same_st", fun _ => Spec.sameSt, .of fun C => C.procBody (Kernel.sameSt C.toCde)⟩]

structure PairExample (t : Cde.Ty) where
  name : String
  spec : List t.denote → List t.denote → UInt32
  program : Cde.PairKernel t

def wordPairs : Array (PairExample .u32) :=
  #[
    ⟨"cart", Benchmarks.Spec.cart, Benchmarks.Kernel.cart⟩,
    ⟨"dot_product", Benchmarks.Spec.dotProduct, Benchmarks.Kernel.dotProduct⟩,
    ⟨"flatmap_after_zipwith", Benchmarks.Spec.flatMapAfterZipWith, Benchmarks.Kernel.flatMapAfterZipWith⟩,
    ⟨"zipwith_after_flatmap", Benchmarks.Spec.zipWithAfterFlatMap, Benchmarks.Kernel.zipWithAfterFlatMap⟩,
    ⟨"flat_map_take", Benchmarks.Spec.flatMapTake, Benchmarks.Kernel.flatMapTake⟩,
    ⟨"zip_filter_filter", Benchmarks.Spec.zipFilterFilter, Benchmarks.Kernel.zipFilterFilter⟩,
    ⟨"zip_flat_flat", Benchmarks.Spec.zipFlatFlat, Benchmarks.Kernel.zipFlatFlat⟩]

def bytePairs : Array (PairExample .u8) :=
  #[⟨"decoding", Benchmarks.Spec.decoding, Benchmarks.Kernel.decoding⟩]

/-- Compile all runnable kernels with their native ABI signatures. -/
def compileModule : Except String AArch64.Module := do
  let squares64 ← KrakenCde.compileKernel "sum_squares_u64" (Benchmarks.Kernel.sumOfSquaresProc 0)
  let unary ← arrayExamples.mapM fun e => KrakenCde.compileArray .u32 .u32 e.name e.program
  let closed ← closedExamples.mapM fun e => KrakenCde.compileKernel e.name e.program
  let words ← wordPairs.mapM fun e => KrakenCde.compilePair e.name e.program
  let bytes ← bytePairs.mapM fun e => KrakenCde.compilePair e.name e.program
  return squares64 ++ unary ++ closed.flatten ++ words ++ bytes

end LeanGen.Examples.Strymonas
