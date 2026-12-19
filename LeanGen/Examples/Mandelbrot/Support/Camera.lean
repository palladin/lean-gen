import LeanGen.Examples.Mandelbrot.Support.Scene

/-! Camera motion for the Mandelbrot animation. The center and pixel offsets use
binary64 until the point is converted to binary32 for the orbit. -/

set_option autoImplicit false

namespace LeanGen.Examples.Mandelbrot.Spec

/-- Center of the image and the rotated step to the next pixel on the right. -/
structure View where
  x : Float
  y : Float
  dx : Float
  dy : Float

def smooth (lo hi x : Float) : Float :=
  let u := (x - lo) / (hi - lo)
  let f := if u < 0 then 0 else if u > 1 then 1 else u
  f * f * (3 - 2 * f)

/-- A full turn of the clock zooms into Seahorse Valley and back. -/
def view (phase : Float) : View :=
  let t := 6.283185307179586 * phase
  let depth := 0.5 - 0.479 * t.cos - 0.021 * (3 * t).cos
  let z := 9.635 * depth
  let span := 4.25 * (-z).exp
  let angle := depth * (1.43 + 1.24 * t.sin)
  let valley := smooth 0 1.7 z * (1 - smooth 2.45 4.1 z)
  let x := 0.02 - 0.06 * valley - 0.048 * t.sin * depth -
    0.066 * smooth 3.2 4.3 z * (1 - smooth 5.3 6.35 z)
  let y := -0.031 + 0.292 * valley + 0.055 * depth +
    0.12 * smooth 3.3 4.7 z * (1 - smooth 5.25 6.3 z)
  let step := span / width.toUInt32.toFloat
  ⟨-0.743643887037151 + span * x, 0.131825904205330 + span * y,
    step * angle.cos, step * angle.sin⟩

end LeanGen.Examples.Mandelbrot.Spec
