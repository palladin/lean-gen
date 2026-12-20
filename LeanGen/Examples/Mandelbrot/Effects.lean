/-! A clock supplies one timestamp per frame. A canvas receives packed RGB
pixels in row-major order. Only the outer loop needs a window. -/

set_option autoImplicit false

namespace LeanGen.Examples.Mandelbrot

structure Clock (Read : Type) where
  elapsedMs : Read

structure Canvas (Index Color Write : Type) where
  putPixel : Index → Color → Write

/-- The window observes complete frames. The handler supplies the frame
representation and implements all interactions with the display. -/
structure Window (m : Type → Type) (Frame : Type) where
  create : String → Nat → Nat → m Unit
  close : m Unit
  shouldQuit : m Bool
  present : Frame → m Unit
  setTitle : String → m Unit

/-- Release a successfully opened window on normal return or an exception. -/
def Window.bracket {m : Type → Type} [Monad m] [MonadFinally m] {α : Type}
    (create close : m Unit) (body : Unit → m α) : m α := do
  create
  try body () finally close

end LeanGen.Examples.Mandelbrot
