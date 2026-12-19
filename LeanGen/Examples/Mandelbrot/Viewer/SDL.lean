import LeanGen.Examples.Mandelbrot.Effects
import LeanGen.Examples.Mandelbrot.Support.Scene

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
opaque setTitle (title : @& String) : IO Unit

def withWindow {α : Type} (title : String)
    (use : Window (IO Bool) (ByteArray → IO Unit) → IO α) : IO α := do
  create title width.toUInt32 height.toUInt32
  try
    use ⟨shouldQuit, present⟩
  finally
    close

end LeanGen.Examples.Mandelbrot.SDL
