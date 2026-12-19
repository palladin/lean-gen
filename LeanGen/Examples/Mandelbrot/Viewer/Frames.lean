import LeanGen.Examples.Mandelbrot.Support.Numeric
import LeanGen.Runtime

/-! The Linux viewer passes elapsed milliseconds and an owned byte array to the
generated wrapper. The optimized Cde kernel writes packed 0x00RRGGBB pixels. -/

set_option autoImplicit false

namespace LeanGen.Examples.Mandelbrot.Frames

private def count := width * height

@[extern "lean_gen_render"]
private opaque invoke (ms : UInt64) (frame : ByteArray) : ByteArray

/-- Only the prefix containing the image is written. Ensure the object is unique before
giving its storage to the native renderer, including when a caller retains the old frame. -/
def render (ms : UInt64) (output : ByteArray) : IO ByteArray := do
  unless output.size ≥ 4 * count && output.size % 4 == 0 do
    throw <| IO.userError "Invalid Mandelbrot frame capacity"
  return invoke ms output.markLinear

def empty : ByteArray := ⟨Array.replicate (4 * count) 0⟩

end LeanGen.Examples.Mandelbrot.Frames
