import LeanGen.Examples.Mandelbrot.Support.Numeric
import LeanGen.Kraken.Runtime

/-! Frame I/O for the optimized Cde kernel. It writes packed 0x00RRGGBB pixels.
Little-endian words are already in ffplay's bgr0 byte order. -/

set_option autoImplicit false

namespace LeanGen.Examples.Mandelbrot.Frames

private def count := width * height

@[extern "lean_gen_apply"]
private opaque invoke (selector : UInt64) (frame : ByteArray) : ByteArray

/-- The native adapter consumes a fresh byte buffer. The three argument words
hold the phase bits, pixel capacity and byte offset to the output array. -/
def render (phase : Float) (output : ByteArray) : IO ByteArray := do
  unless output.size ≥ 4 * count && output.size % 4 == 0 do
    throw <| IO.userError "Invalid Mandelbrot frame capacity"
  let offset := 3 * 8
  let mut args := ByteArray.emptyWithCapacity (offset + output.size)
  for word in #[phase.toBits, (output.size / 4).toUInt64, offset.toUInt64] do
    for i in [0:8] do args := args.push (word >>> (8 * i).toUInt64).toUInt8
  -- Viewer.entries places the optimized kernel at index zero on both targets.
  let result := invoke 0 (args ++ output)
  unless (result.extract 0 8).toUInt64LE! == count.toUInt64 do
    throw <| IO.userError "Incomplete Mandelbrot frame"
  return result.extract offset result.size

def frame (phase : Float) : IO ByteArray :=
  render phase ⟨Array.replicate (4 * count) 0⟩

end LeanGen.Examples.Mandelbrot.Frames
