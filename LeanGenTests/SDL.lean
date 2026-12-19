import LeanGen.Examples.Mandelbrot.Viewer.SDL

/-! Run with SDL_VIDEODRIVER=dummy to exercise the window without a display. -/

set_option autoImplicit false

open LeanGen.Examples.Mandelbrot

def main : IO Unit := do
  SDL.withWindow "Mandelbrot" fun window => do
    let frame : ByteArray := ⟨Array.replicate (4 * width * height) 0⟩
    let draw := fun (_ : UInt64) (pixels : ByteArray) => pure (f := IO) pixels
    let some _ ← window.step ⟨pure 0⟩ draw frame
      | throw (IO.userError "Unexpected close before presenting the frame")
    SDL.setTitle "Mandelbrot · frame presented"
    let badFrame ← (window.present ByteArray.empty).toBaseIO
    if badFrame.isOk then throw (IO.userError "Accepted an empty framebuffer")
