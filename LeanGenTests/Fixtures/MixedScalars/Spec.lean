/-! Scale signed samples by binary32 gains, quantize to bytes and sum the output levels. -/
set_option autoImplicit false

namespace LeanGenTests.Fixtures.MixedScalars.Spec

def level (sample : Int16) (gain : Float32) : UInt8 :=
  (sample.toFloat32 * gain).toUInt8

def sumLevels (samples : List Int16) (gains : List Float32) : UInt64 :=
  samples
    |>.zipWith (fun s g => (level s g).toUInt64) gains
    |>.foldl (· + ·) 0

end LeanGenTests.Fixtures.MixedScalars.Spec
