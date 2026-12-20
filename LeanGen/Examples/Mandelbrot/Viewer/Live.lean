import LeanGen.Examples.Mandelbrot.Spec
import LeanGen.Examples.Mandelbrot.Viewer.Frames
import LeanGen.Examples.Mandelbrot.Viewer.SDL

/-! Supply SDL3, the monotonic clock and the native Cde renderer to the demo. -/

set_option autoImplicit false

open LeanGen.Examples.Mandelbrot

def main : IO Unit :=
  Spec.demoWith SDL.window IO.monoMsNow Frames.render Frames.empty
