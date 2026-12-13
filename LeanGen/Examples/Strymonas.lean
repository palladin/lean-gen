import LeanGen.Kraken.Compiler
import LeanGen.Examples.Strymonas.RunLengthEncoding.Correctness
import LeanGen.Examples.Strymonas.Benchmarks.Correctness

/-! Strymonas v2.1.1 microbenchmarks and run-length encoding.
The decoding benchmark uses the run-length codec in `RunLengthEncoding.Spec`. -/

set_option autoImplicit false

namespace LeanGen.Examples.Strymonas

structure ArrayExample (g : Native.Generator) where
  name : String
  spec : List Int32 → Int64
  program : g.ArrayArg 0 .i32 → g.Stm .empty .i64

def arrayExamples (g : Native.Generator) : Array (ArrayExample g) :=
  let C := g.backend
  #[⟨"sum_squares", Benchmarks.Spec.sumOfSquares, Benchmarks.Kernel.sumOfSquares C⟩,
    ⟨"sum", Benchmarks.Spec.sum, Benchmarks.Kernel.sum C⟩,
    ⟨"sum_squares_even", Benchmarks.Spec.sumOfSquaresEven, Benchmarks.Kernel.sumOfSquaresEven C⟩]

/-- The decoder has byte inputs in its spec and signed words in its native arrays. -/
structure PairExample (src dst : Cde.Scalar) (α : Type := src.denote) where
  name : String
  spec : List α → List α → dst.denote
  program : (C : Cde) → {n m : Cde.Dim} →
    C.Exp .empty (.array n (.scalar src)) → C.Exp .empty (.array m (.scalar src)) →
      C.Stm .empty (.scalar dst)

def wordPairs : Array (PairExample .i32 .i64) :=
  #[
    ⟨"cart", Benchmarks.Spec.cart, Benchmarks.Kernel.cart⟩,
    ⟨"dot_product", Benchmarks.Spec.dotProduct, Benchmarks.Kernel.dotProduct⟩,
    ⟨"flatmap_after_zipwith", Benchmarks.Spec.flatMapAfterZipWith, Benchmarks.Kernel.flatMapAfterZipWith⟩,
    ⟨"zipwith_after_flatmap", Benchmarks.Spec.zipWithAfterFlatMap, Benchmarks.Kernel.zipWithAfterFlatMap⟩,
    ⟨"flat_map_take", Benchmarks.Spec.flatMapTake, Benchmarks.Kernel.flatMapTake⟩,
    ⟨"zip_filter_filter", Benchmarks.Spec.zipFilterFilter, Benchmarks.Kernel.zipFilterFilter⟩,
    ⟨"zip_flat_flat", Benchmarks.Spec.zipFlatFlat, Benchmarks.Kernel.zipFlatFlat⟩]

def bytePairs : Array (PairExample .i32 .i64 UInt8) :=
  #[⟨"decoding", Benchmarks.Spec.decoding, Benchmarks.Kernel.decoding⟩]

/-- Compile the byte codec and the adjacent-run counter as three separate functions. -/
def RunLengthEncoding.compileModule (g : Native.Generator) : Except String (Native.Module g.D) := do
  let C := g.top
  g.verify id #[
    ← g.compileProc "rle_encode" (RunLengthEncoding.Kernel.encodeProc C),
    ← g.compileProc "rle_decode" (RunLengthEncoding.Kernel.decodeProc C),
    ← g.compileProc "rle_apples" (RunLengthEncoding.Kernel.applesProc C)]

/-- Compile the eleven microbenchmarks with their native ABI signatures. -/
def compileModule (g : Native.Generator) : Except String (Native.Module g.D) := do
  let unary ← (arrayExamples g).mapM fun e => g.compileArray .i32 .i64 e.name e.program
  let words ← wordPairs.mapM fun e => g.compileArrays .i32 .i32 .i64 e.name (e.program g.backend)
  let bytes ← bytePairs.mapM fun e => g.compileArrays .i32 .i32 .i64 e.name (e.program g.backend)
  return unary ++ words ++ bytes

end LeanGen.Examples.Strymonas
