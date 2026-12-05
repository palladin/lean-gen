/-! Finite sample references for `stream_streamit_sdr_fn.ml`.
The release supplies the FIR weights and demodulator gain at generation time. -/

set_option autoImplicit false

namespace LeanGen.Examples.Strymonas.StreamItFm.Spec

/-- Coefficient zero multiplies the newest sample. Full windows start `decimation + 1` samples
apart. The upstream window requires at least two taps and a stride at most the tap count. -/
def firFilter (weights samples : Array Float32) (decimation : Nat := 0) : Array Float32 := Id.run do
  if weights.isEmpty || samples.size < weights.size then return #[]
  let stride := decimation + 1
  let count := (samples.size - weights.size) / stride + 1
  return Array.ofFn (n := count) fun i =>
    let start := i.val * stride
    let window := samples |>.extract start (start + weights.size) |>.reverse
    let products := weights |>.zipWith (· * ·) window
    products |>.foldl (· + ·) (products[0]? |>.getD 0) (start := 1)

def monauralize (stereo : List (Float32 × Float32)) : List Float32 :=
  stereo |>.map fun (left, right) => 0.5 * (left + right)

/-- Apply atan to the product of successive real samples. -/
def fmDemodulator (gain : Float32) (samples : List Float32) : List Float32 :=
  samples |>.zipWith (fun previous current => gain * ((current * previous) |>.atan))
    (samples |>.drop 1)

end LeanGen.Examples.Strymonas.StreamItFm.Spec
