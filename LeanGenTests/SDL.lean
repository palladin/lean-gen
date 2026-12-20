import LeanGen.Examples.Mandelbrot.Spec
import LeanGen.Examples.Mandelbrot.Viewer.SDL

/-! Run with SDL_VIDEODRIVER=dummy to exercise the window without a display. -/

set_option autoImplicit false

open LeanGen.Examples.Mandelbrot

def main : IO Unit := do
  -- The dimensions must be checked before narrowing them to the native ABI.
  for (w, h) in #[(0, 1), (1, 0), (2^32 + 1, 1), (1, 2^32 + 1)] do
    if (← (SDL.window.create "invalid dimensions" w h).toBaseIO).isOk then
      SDL.window.close
      throw (IO.userError s!"Accepted invalid window dimensions {w} × {h}")
  let shown ← IO.mkRef false
  let window : Window IO ByteArray := { SDL.window with
    shouldQuit := do return (← shown.get) || (← SDL.window.shouldQuit)
    present := fun pixels => do
      SDL.window.present pixels
      let badFrame ← (SDL.window.present ByteArray.empty).toBaseIO
      if badFrame.isOk then throw (IO.userError "Accepted an empty framebuffer")
      shown.set true
  }
  let frame : ByteArray := ⟨Array.replicate (4 * width * height) 0⟩
  let run := fun clock => Spec.demoWith window clock (fun _ pixels => pure pixels) frame
  let showOnce : IO Unit := do
    shown.set false
    run IO.monoMsNow
    unless ← shown.get do throw (IO.userError "Unexpected close before presenting the frame")
  showOnce
  -- A failed initial clock read must also release the window before reopening.
  let failed ← (run (throw (IO.userError "clock failure"))).toBaseIO
  unless failed matches .error (.userError "clock failure") do
    throw (IO.userError "Unexpected result after failing the initial clock read")
  showOnce
