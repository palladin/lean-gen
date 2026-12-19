import LeanGen.Examples.Strymonas.RunLengthEncoding.Correctness
import LeanGen.Examples.Strymonas.Benchmarks.Correctness

/-! Strymonas v2.1.1 microbenchmarks and run-length encoding.
The decoding benchmark uses the run-length codec in `RunLengthEncoding.Spec`. -/

set_option autoImplicit false

namespace LeanGen.Examples.Strymonas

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

end LeanGen.Examples.Strymonas
