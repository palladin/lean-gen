import LeanGen.Semantics.Proc
import LeanGen.Examples.SDR

/-! Reference cases for the finite signal-processing examples, in the order of the SDR paper. -/

set_option autoImplicit false

namespace LeanGenTests.SDR

open LeanGen.Examples.SDR

section
open AmRadio.Spec

#guard amModulate 2 0.5 [0, 1] [1, -1, 1, -1] == [1, -1, 1.5, -1.5]
#guard decimate 2 [1, 2, 3, 4, 5] == [2, 4]
#guard ([4, 7, 9] |> upsample 3 |> decimate 3) == [4, 7, 9]
#guard demodulate 2 [1, -2, 3, 4] == [0, 4]
-- The positive carrier peak lands at the end of each pair.
#guard (amModulate 2 0.5 [0, 1] [-1, 1, -1, 1] |> demodulate 2) == [1, 1.5]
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

#guard ((LeanGen.Semantics.runProc "fm_mono" StreamItFm.Kernel.monauralizeProc).toOption.bind fun f =>
  (f #[1, 3] #[3, 7, 0] #[9, 9, 9, 9]).toOption) == some (2, #[2, 5, 9, 9])

end LeanGenTests.SDR
