import LeanGen.Examples.Mandelbrot.Support.Numeric
import LeanGen.Runtime

/-! The Linux viewer passes the phase and an owned ByteArray to the generated wrapper.
The optimized Cde kernel writes packed 0x00RRGGBB pixels in ffplay's bgr0 byte order. -/

set_option autoImplicit false

namespace LeanGen.Examples.Mandelbrot.Frames

private def count := width * height

@[extern "lean_gen_render"]
private opaque invoke (phase : UInt64) (frame : ByteArray) : ByteArray

/-- Only the prefix containing the image is written. Ensure the object is unique before
giving its storage to the native renderer, including when a caller retains the old frame. -/
def render (phase : Float) (output : ByteArray) : IO ByteArray := do
  unless output.size ≥ 4 * count && output.size % 4 == 0 do
    throw <| IO.userError "Invalid Mandelbrot frame capacity"
  return invoke phase.toBits output.markLinear

def frame (phase : Float) : IO ByteArray :=
  render phase ⟨Array.replicate (4 * count) 0⟩

end LeanGen.Examples.Mandelbrot.Frames
