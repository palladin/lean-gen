/-! A clock supplies one timestamp per frame. A canvas receives packed RGB
pixels in row-major order. Only the outer loop needs a window. -/

set_option autoImplicit false

namespace LeanGen.Examples.Mandelbrot

structure Clock (Read : Type) where
  elapsedMs : Read

structure Canvas (Index Color Write : Type) where
  putPixel : Index → Color → Write

structure Window (Poll Present : Type) where
  shouldQuit : Poll
  present : Present

/-- Check for a close request before sampling the clock or touching the next frame.
The renderer can reuse the previous frame's storage once presentation returns. -/
def Window.step {m : Type → Type} [Monad m] {Frame : Type}
    (clock : Clock (m UInt64)) (window : Window (m Bool) (Frame → m Unit))
    (draw : UInt64 → Frame → m Frame) (buffer : Frame) : m (Option Frame) := do
  if ← window.shouldQuit then return none
  let pixels ← draw (← clock.elapsedMs) buffer
  window.present pixels
  return some pixels

end LeanGen.Examples.Mandelbrot
