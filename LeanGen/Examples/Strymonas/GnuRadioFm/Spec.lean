/-! Finite I/Q sample reference for the two quadrature demodulators in `stream_gnuradio_sdr_fn.ml`. -/

set_option autoImplicit false

namespace LeanGen.Examples.Strymonas.GnuRadioFm.Spec

/-- Form current * conjugate(previous), then scale its phase. Passing `Float32.atan2` gives
the reference for measuring either of the source's fast atan2 approximations. -/
def demodQuadFm (atan2 : Float32 → Float32 → Float32) (gain : Float32)
    (samples : List (Float32 × Float32)) : List Float32 :=
  samples |>.zipWith (fun (pi, pq) (i, q) =>
    let real := i * pi + q * pq
    let imag := q * pi - i * pq
    gain * atan2 imag real) (samples |>.drop 1)

end LeanGen.Examples.Strymonas.GnuRadioFm.Spec
