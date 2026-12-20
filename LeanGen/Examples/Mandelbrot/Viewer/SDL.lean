import LeanGen.Examples.Mandelbrot.Effects

/-! The SDL3 window is owned by the main thread for the lifetime of the callback. -/

set_option autoImplicit false

namespace LeanGen.Examples.Mandelbrot.SDL

@[extern "lean_gen_sdl_open"]
private opaque create (title : @& String) (w h : UInt32) : IO Unit

@[extern "lean_gen_sdl_close"]
private opaque close : IO Unit

@[extern "lean_gen_sdl_quit_requested"]
private opaque shouldQuit : IO Bool

@[extern "lean_gen_sdl_present"]
private opaque present (pixels : @& ByteArray) : IO Unit

@[extern "lean_gen_sdl_title"]
private opaque setTitle (title : @& String) : IO Unit

def window : Window IO ByteArray where
  create title w h := do
    -- SDL uses signed int for the doubled window size and the texture pitch in bytes.
    unless 0 < w ∧ 0 < h ∧ 4 * w < 2^31 ∧ 2 * h < 2^31 do
      throw (IO.userError s!"Invalid Mandelbrot dimensions {w} × {h}")
    create title w.toUInt32 h.toUInt32
  close := close
  shouldQuit := shouldQuit
  present := present
  setTitle := setTitle

end LeanGen.Examples.Mandelbrot.SDL
