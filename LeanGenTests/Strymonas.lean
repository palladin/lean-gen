import LeanGen.Examples.Strymonas

/-! Source fixtures and finite reference cases for proposed kernels. -/

set_option autoImplicit false

namespace LeanGenTests.Strymonas

open LeanGen.Examples.Strymonas

section
open Spec

example : exDot [1, 2, 3] [4, 5, 6] = 32 := by decide
example : exDot [1, 2, 3] [4] = 4 := by decide
#guard cart [1, 2, 3] [1.0, 2.0] == [(1, 1.0), (1, 2.0), (2, 1.0), (2, 2.0), (3, 1.0), (3, 2.0)]
#guard join1 [-2, 0] [-2.9, 0.3, 1.0] == [(-2, -2.9), (0, 0.3)]
#guard join [("a", 1), ("b", 2), ("c", 3)] [(1, 1.0), (2, 12.0), (4, 20.0)] == [("b", 24.0)]
example : minMax 1000 (-1000) [10, -100, 0, 500, 100] = (-100, 500) := by decide
example : minMax 1000 (-1000) [] = (1000, -1000) := rfl
example : paperTest = [(0, 2), (16, 4)] := by decide
end

section
open RunLengthEncoding.Spec

example : encode [true, true, false, true, false, false, true] = [0, 0, 1, 2] := by decide
example : (List.replicate 254 false |> encode) = [] := by decide +kernel
example : ((List.replicate 255 false ++ [true]) |> encode) = [255, 0] := by decide +kernel
example : decode [1, 0, 255, 1] = [false, true, true] ++ List.replicate 255 false ++ [false, true] := by
  decide +kernel
example : ([0, 1, 2, 3, 4, 0, 1, 255, 0, 255, 255, 0] |> decode |> encode) =
    [0, 1, 2, 3, 4, 0, 1, 255, 0, 255, 255, 0] := by decide +kernel
example : apples [41, 41, 41, 41, 42, 42, 42, 43, 43, 41] =
    [(41, 4), (42, 3), (43, 2), (41, 1)] := by decide
example : apples ([] : List Nat) = [] := rfl
example : apples [41] = [(41, 1)] := rfl
end

section
open SlidingWindow.Spec

#guard averages 2 [1, 2, 3, 4, 5, 6, 7] == [1.5, 2.5, 3.5, 4.5, 5.5, 6.5]
#guard averages 3 [1, 2, 3, 4, 5, 6, 7] == [2.0, 3.0, 4.0, 5.0, 6.0]
#guard averages 3 [1, 2] == []
#guard scaledOdd [1, 2, 3, 4, 5, 6, 7, 8, 9] == [(1, 9.0), (2, 15.0), (3, 21.0)]
#guard indexedOdd [1, 2, 3, 4, 5, 6, 7, 8, 9] == [103, 205, 307]
end

section
open Benchmarks.Spec

example : cart [1, 2] [3, 4, 5] = 36 := by decide
example : dotProduct [1, 2] [3, 4, 5] = 11 := by decide
/- The release adds each y to the doubled x in flatMapAfterZip. -/
example : flatMapAfterZipWith [2] [3] = 7 := by decide
example : flatMapAfterZipWith [1, 2] [3, 4, 5] = 42 := by decide
example : zipWithAfterFlatMap [1, 2] [3, 4, 5] = 12 := by decide
example : flatMapTake [1, 2] [3, 4, 5] = 36 := by decide
example : zipFilterFilter [7, 8, 9] [5, 6] = 14 := by decide
example : zipFlatFlat [1, 2] [3, 4, 5] = 51 := by decide
example : decoding [0, 1, 255, 0, 255, 1, 255, 255] [1, 0, 255, 0, 255, 255, 0, 255, 255, 255, 1] = 6 := by
  decide +kernel
end

section
open AmRadio.Spec

#guard amModulate 2 0.5 [0, 1] [1, -1, 1, -1] == [1, -1, 1.5, -1.5]
#guard decimate 2 [1, 2, 3, 4, 5] == [2, 4]
#guard ([4, 7, 9] |> upsample 3 |> decimate 3) == [4, 7, 9]
#guard demodulate 2 [1, -2, 3, 4] == [0, 4]
end

section
open StreamItFm.Spec

#guard firFilter #[2, 1] #[1, 2, 3, 4, 5, 6] 1 == #[5, 11, 17]
#guard firFilter #[2, 1] #[1] == #[]
#guard monauralize [(1, 3), (-1, 1)] == [2, 0]
#guard fmDemodulator 2 [1, 0, 1, -1] == [0, 0, 2 * Float32.atan (-1)]
end

-- A quarter turn and its reverse expose both the component order and the conjugate sign.
#guard GnuRadioFm.Spec.demodQuadFm Float32.atan2 1 [(1, 0), (0, 1), (1, 0)] ==
  [Float32.atan2 1 0, Float32.atan2 (-1) 0]
#guard [(1, 0)] |> GnuRadioFm.Spec.demodQuadFm Float32.atan2 1 |>.isEmpty

end LeanGenTests.Strymonas
