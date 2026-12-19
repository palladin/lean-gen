import LeanGen.Examples.Mandelbrot.Viewer.Frames
import LeanGen.Examples.Mandelbrot.Viewer.Fps
import LeanGen.Examples.Mandelbrot.Viewer.SDL

/-! Single-threaded SDL3 viewer for the optimized Cde kernel. -/

set_option autoImplicit false

open LeanGen.Examples.Mandelbrot

def main : IO Unit := do
  let title := s!"Mandelbrot · {width}×{height} · Q to quit"
  SDL.withWindow title fun window => do
    let start ← IO.monoMsNow
    let clock : Clock (IO UInt64) := ⟨do return ((← IO.monoMsNow) - start).toUInt64⟩
    let mut fps : Fps := { startMs := start }
    let mut pixels := Frames.empty
    repeat
      let some frame ← window.step clock Frames.render pixels | break
      pixels := frame
      let next := fps.tick (← IO.monoMsNow)
      if next.label != fps.label then SDL.setTitle s!"{title} · {next.label}"
      fps := next
