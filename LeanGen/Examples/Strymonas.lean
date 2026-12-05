import LeanGen.CCde
import LeanGen.Examples.Strymonas.AmRadio.Spec
import LeanGen.Examples.Strymonas.Benchmarks.Correctness
import LeanGen.Examples.Strymonas.Correctness
import LeanGen.Examples.Strymonas.GnuRadioFm.Spec
import LeanGen.Examples.Strymonas.SlidingWindow.Spec
import LeanGen.Examples.Strymonas.StreamItFm.Spec

/-! Runnable examples used by both the C emitter and the compiled-C/spec tests. -/

set_option autoImplicit false

namespace LeanGen.Examples.Strymonas

structure Example (Input : Type) where
  name : String
  spec : Input → UInt32
  program : CCde.backend.Stm Unit .u32

def arrayExamples : Array (Example (List UInt32)) :=
  let C := CCde.backend
  #[⟨"sum_squares", Benchmarks.Spec.sumOfSquares, Benchmarks.Kernel.sumOfSquares C CCde.input⟩,
    ⟨"sum", Benchmarks.Spec.sum, Benchmarks.Kernel.sum C CCde.input⟩,
    ⟨"sum_squares_even", Benchmarks.Spec.sumOfSquaresEven, Benchmarks.Kernel.sumOfSquaresEven C CCde.input⟩]

def closedExamples : Array (Example Unit) := #[
  ⟨"ex2", fun _ => Spec.ex2, Kernel.ex2 CCde.backend⟩,
  ⟨"same_st", fun _ => Spec.sameSt, Kernel.sameSt CCde.backend⟩]

def kernels : Array (String × CCde.backend.Stm Unit .u32) :=
  let arrays := arrayExamples |>.map fun e => (e.name, e.program)
  let closed := closedExamples |>.map fun e => (e.name, e.program)
  arrays ++ closed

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

/-- All runnable kernels, rendered with their corresponding C signatures. -/
def renderKernels : Array String :=
  let unary := kernels |>.map fun (name, body) => CCde.render name body
  let words := wordPairs |>.map fun e => CCde.renderPair .word e.name e.program
  let bytes := bytePairs |>.map fun e => CCde.renderPair .byte e.name e.program
  let squares64 := CCde.renderArray .u64 .u64 "sum_squares_u64" (Benchmarks.Kernel.sumOfSquares CCde.backend)
  #[squares64] ++ unary ++ words ++ bytes

end LeanGen.Examples.Strymonas
