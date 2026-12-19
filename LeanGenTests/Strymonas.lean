import LeanGen.Semantics.Proc
import LeanGen.Examples.Strymonas

/-!
# Strymonas v2.1.1

These examples exercise the specifications for all 11 selected microbenchmarks.
In LeanGen/Examples/Strymonas/Benchmarks, `Kernel.lean` implements them in Cde.
`Correctness.lean`, `PairCorrectness.lean` and `CursorCorrectness.lean` prove that
the kernels evaluate to the specified results.

The input profiles and the two omitted megamorphic workloads are listed in
docs/strymonas-v2-examples.json. The native tests in LeanGenTests/VerifiedC.lean
use reduced sizes and cover unequal lengths and take limits inside a row.

Upstream benchmark code and paper
https://github.com/strymonas/strymonas-ocaml/tree/69e20137a88d7bd44c6ca14158e057efcd9c20e1
https://arxiv.org/pdf/2412.15768#page=41
-/

set_option autoImplicit false

namespace LeanGenTests.Strymonas

open LeanGen.Examples.Strymonas

section
open Benchmarks.Spec

/-! ## Reductions

Following upstream's `sum_int_long`, each term is computed in Int32, then
sign-extended and added to an Int64 accumulator. The total can cross either
32-bit boundary. A product can also wrap before it reaches the accumulator.
-/
example : sum [Int32.maxValue, Int32.maxValue, 2] = 4_294_967_296 := by decide
example : sum [Int32.minValue, -1] = -2_147_483_649 := by decide
example : sumOfSquares [-40_000, 40_000, -40_000] = 4_800_000_000 := by decide
example : sumOfSquaresEven [-3, -2, -1, 0, 1] = 4 := by decide
example : sumOfSquares [65_536] = 0 := by decide

/-! ## Combining two inputs

The Cartesian product adds all six pairwise products. The dot product stops
when the shorter list ends, so it only adds 1 × 3 and 2 × 4.
-/
example : cart [1, 2] [3, 4, 5] = 36 := by decide
example : dotProduct [1, 2] [3, 4, 5] = 11 := by decide
example : dotProduct [-40_000, -40_000, -40_000] [40_000, 40_000, 40_000] =
    -4_800_000_000 := by decide

-- In flatMapAfterZipWith each y is added to the doubled x.
example : flatMapAfterZipWith [2] [3] = 7 := by decide
example : flatMapAfterZipWith [1, 2] [3, 4, 5] = 42 := by decide
example : zipWithAfterFlatMap [1, 2] [3, 4, 5] = 12 := by decide
example : flatMapTake [1, 2] [3, 4, 5] = 36 := by decide
example : zipFilterFilter [-8, 9] [-7, 6] = 15 := by decide
example : zipFilterFilter [7, 8, 9] [5, 6] = 14 := by decide
example : zipFlatFlat [1, 2] [3, 4, 5] = 51 := by decide

-- The spec decodes bytes. The kernel reads byte values stored in Int32 arrays.
-- It counts set bits in the pointwise OR up to the shorter decoded length.
example : decoding [0, 1, 255, 0, 255, 1, 255, 255] [1, 0, 255, 0, 255, 255, 0, 255, 255, 255, 1] = 6 := by
  decide +kernel
end

/-! ## Run-length encoding

A byte below 255 encodes a run of zeros and one terminating bit.
A byte of 255 contributes only zeros. Short trailing zero runs are discarded.
-/
section
open RunLengthEncoding.Spec

example : encode [true, true, false, true, false, false, true] = [0, 0, 1, 2] := by decide
example : (List.replicate 254 false |> encode) = [] := by decide +kernel
example : ((List.replicate 255 false ++ [true]) |> encode) = [255, 0] := by decide +kernel
example : decode [1, 0, 255, 1] = [false, true, true] ++ List.replicate 255 false ++ [false, true] := by
  decide +kernel
example : ([0, 1, 2, 3, 4, 0, 1, 255, 0, 255, 255, 0] |> decode |> encode) =
    [0, 1, 2, 3, 4, 0, 1, 255, 0, 255, 255, 0] := by decide +kernel

-- Upstream's apples.ml counts adjacent equal values. A later 41 starts a new run.
example : apples [41, 41, 41, 41, 42, 42, 42, 43, 43, 41] =
    [(41, 4), (42, 3), (43, 2), (41, 1)] := by decide
example : apples ([] : List Nat) = [] := rfl
example : apples [41] = [(41, 1)] := rfl
end

-- Exercise the procedure binders too. Each array has a different runtime dimension.
#guard ((LeanGen.Semantics.runProc "rle_decode" RunLengthEncoding.Kernel.decodeProc).toOption.bind fun f =>
  (f #[2, 0] #[9, 9, 9, 9, 9]).toOption) == some (4, #[0, 0, 1, 1, 9])

end LeanGenTests.Strymonas
