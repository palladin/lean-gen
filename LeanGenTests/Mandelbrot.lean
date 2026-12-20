import LeanGen.Examples.Mandelbrot.Proofs.Viewer

/-! Independent checks of the orbit, pixel coordinates, animation clock and viewer events. -/

set_option autoImplicit false

namespace LeanGenTests.Mandelbrot
open LeanGen.Examples.Mandelbrot

-- Starting at zero, even a point outside the disk takes one iteration to escape.
#guard Spec.escape 3 0 0 == 0
#guard Spec.escape 3 0 24 == 1
#guard Spec.escape 2 0 24 == 2
#guard Spec.escape 1 0 24 == 3
#guard Spec.escape 0 0 24 == 24
#guard Spec.escape (-2) 0 24 == 24
#guard Spec.escape 0 1 24 == 24

-- For c = 1 + i the first two iterates are 1 + i and 1 + 3i.
#guard (Spec.orbit ⟨1, 1⟩ 24).count == 2
#guard (Spec.orbit ⟨1, 1⟩ 24).z.re == 1
#guard (Spec.orbit ⟨1, 1⟩ 24).z.im == 3
#guard (Spec.orbit ⟨1, 1⟩ 1).z.im == 1
#guard (Spec.orbit ⟨1, -1⟩ 24).z.im == -3

-- In an unrotated view, columns move right and rows move down.
private def unitView : Spec.View := ⟨0, 0, 1, 0⟩
private def center := height / 2 * width + width / 2
#guard (unitView.point center).re == 0.5
#guard (unitView.point center).im == -0.5
#guard (unitView.point (center - 1)).re == -0.5
#guard (unitView.point (center - width)).im == 0.5

#guard Spec.phaseAt 0 == Spec.phaseAt periodMs
#guard Spec.phaseAt (periodMs + 1) == Spec.phaseAt 1
#guard Spec.phaseAt 5625 == 0.375

-- A trace distinguishes identical final pixels written twice and a late clock read.
private def interleaved : Spec.Trace := Spec.capture (fun ctx => do
  let _ ← ctx.clock.elapsedMs
  ctx.canvas.putPixel 3 0xabcdef
  let _ ← ctx.clock.elapsedMs
  ctx.canvas.putPixel 3 0xabcdef) 42

#guard interleaved.samples == #[(0, 42), (1, 42)]
#guard interleaved.pixels == #[(3, 0xabcdef), (3, 0xabcdef)]
#guard (Viewer.pack #[0x00aabbcc, 0x12345678]).data == #[0xcc, 0xbb, 0xaa, 0, 0x78, 0x56, 0x34, 0x12]

private inductive Event where
  | create (title : String) (width height : Nat)
  | poll | clock | draw (ms : UInt64) | present (frame : UInt64) | title (text : String) | close
  deriving BEq

private structure Script where
  times : List Nat
  events : Array Event := #[]

private def log (event : Event) : StateM Script Unit :=
  modify fun s => { s with events := s.events.push event }

private def window : Window (StateM Script) UInt64 where
  create t w h := log (.create t w h)
  close := log .close
  shouldQuit := do
    log .poll
    return (← get).times.isEmpty
  present frame := log (.present frame)
  setTitle text := log (.title text)

private def nowMs : StateM Script Nat := do
  log .clock
  let s ← get
  set { s with times := s.times.drop 1 }
  return s.times.headD 0

-- Opening and immediately quitting skips the frame and FPS clocks.
#guard ((Spec.demo window nowMs ⟨fun _ _ => pure ()⟩ 0).run { times := [100] }).2.events ==
  #[.create Spec.title width height, .clock, .poll, .close]

-- The first measurement changes the title. The second keeps it unchanged.
private def scripted : Array Event :=
  let draw := fun ms previous => do
    log (.draw ms)
    return previous + ms
  ((Spec.demoWith window nowMs draw 7).run { times := [100, 142, 1100, 1101, 1102] }).2.events

#guard scripted == #[.create Spec.title width height, .clock,
  .poll, .clock, .draw 42, .present 49, .clock, .title s!"{Spec.title} · 1.0 FPS",
  .poll, .clock, .draw 1001, .present 1050, .clock, .poll, .close]

#guard (Spec.Fps.tick { startMs := 0, frames := 23 } 1000).label == "24.0 FPS"

end LeanGenTests.Mandelbrot
