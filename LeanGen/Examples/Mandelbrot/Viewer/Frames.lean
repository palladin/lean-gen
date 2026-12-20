import LeanGen.Examples.Mandelbrot.Support.Numeric
import LeanGen.Examples.Mandelbrot.Effects
import LeanGen.Runtime

/-! The viewer and the spec write packed 0x00RRGGBB pixels. The linked renderer
uses the exported functions from `Support.Numeric` and `LeanGen.Runtime`. -/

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

/-- Relation supplied by the linked renderer on a buffer prepared for writing. -/
def Writes (ms : UInt64) (src dst : ByteArray) : Prop :=
  invoke ms src.markLinear = dst

theorem render_eq {ms : UInt64} {src dst : ByteArray}
    (size : src.size = 4 * (width * height)) (writes : Writes ms src dst) :
    render ms src = pure dst := by
  unfold Writes at writes
  rw [← writes]
  simp [render, count, size]

def empty : ByteArray := ⟨Array.replicate (4 * count) 0⟩

/-- Store the four bytes of one pixel at its destination. -/
def write (s : ByteArray) (i : Nat) (x : UInt32) : ByteArray :=
  let byte := fun j : Nat => (x >>> (8 * j).toUInt32).toUInt8
  let k := 4 * i
  s.set! k (byte 0) |>.set! (k + 1) (byte 1) |>.set! (k + 2) (byte 2) |>.set! (k + 3) (byte 3)

/-- Byte-array handler for the high-level demo, using the display's pixel layout. -/
def canvas : Canvas Nat UInt32 (StateM ByteArray Unit) :=
  ⟨fun i x => modify fun s => write s i x⟩

end LeanGen.Examples.Mandelbrot.Frames
