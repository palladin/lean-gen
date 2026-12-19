import LeanGen.Examples.Mandelbrot.Correctness
import LeanGen.Examples.Mandelbrot.Viewer.Fps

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

private inductive Event where
  | poll | clock | render (ms : UInt64) | present (frame : UInt64)
  deriving BEq

private abbrev Script := StateM (Array Event)

private def stepOnce (quit : Bool) : Option UInt64 × Array Event :=
  let window : Window (Script Bool) (UInt64 → Script Unit) := {
    shouldQuit := do modify (·.push .poll); return quit
    present := fun frame => modify (·.push (.present frame))
  }
  let clock : Clock (Script UInt64) := ⟨do modify (·.push .clock); return 42⟩
  let render := fun ms previous => do
    modify (m := Script) (·.push (.render ms))
    return previous + ms
  (window.step clock render 7).run #[]

#guard stepOnce true == (none, #[.poll])
#guard stepOnce false == (some 49, #[.poll, .clock, .render 42, .present 49])

#guard (Fps.tick { startMs := 0, frames := 23 } 1000).label == "24.0 FPS"

end LeanGenTests.Mandelbrot
