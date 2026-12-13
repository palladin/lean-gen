import LeanGen.Examples.Mandelbrot.Support.Scene

/-! # Mandelbrot specification

`escape` counts iterations for one point. `frame` renders all the pixels at a given
animation phase. Both are ordinary Lean functions. -/

set_option autoImplicit false

namespace LeanGen.Examples.Mandelbrot.Spec

/-- Keep points on the circle of radius two. NaNs fail the ordered comparison. -/
def inside (x y : Float32) : Bool :=
  let r2 := x * x + y * y
  r2 < 4 || r2 == 4

structure Orbit where
  count : UInt32
  x : Float32
  y : Float32

/-- Iterate z ↦ z² + c from (x, y) while the point is in the disk and the
iteration budget has not been exhausted. Each product rounds to binary32. -/
def iterate (cx cy : Float32) : Nat → Float32 → Float32 → UInt32 → Orbit
  | 0, x, y, count => ⟨count, x, y⟩
  | fuel + 1, x, y, count =>
    if inside x y then
      iterate cx cy fuel (x * x - y * y + cx) (x * y + y * x + cy) (count + 1)
    else ⟨count, x, y⟩

/-- The first iteration outside the disk, capped at the requested limit. -/
def escape (cx cy : Float32) (limit : UInt32) : UInt32 :=
  (iterate cx cy limit.toNat 0 0 0).count

structure View where
  x : Float
  y : Float
  dx : Float
  dy : Float

def smooth (lo hi x : Float) : Float :=
  let u := (x - lo) / (hi - lo)
  let f := if u < 0 then 0 else if u > 1 then 1 else u
  f * f * (3 - 2 * f)

/-- A full turn of the clock zooms into Seahorse Valley and back. Keep the
coordinate transform in binary64 until each point is passed to the kernel. -/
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

/-- A fractional escape time avoids visible bands. The low byte wraps the
palette as the phase advances. Points at the iteration limit stay dark. -/
def slot (phase : Float) (z : Orbit) : UInt8 :=
  let r2 := z.x * z.x + z.y * z.y
  let mu := z.count.toFloat + 1 - (0.5 * r2.toFloat.log).log / 0.6931471805599453
  let u := 0.55 * (mu / 2).log + 0.019 * mu - phase + 1.85
  (u * 256).toUInt64.toUInt8

def color (phase : Float) (z : Orbit) : UInt32 :=
  if z.count == limit then 0x030510 else
    let k := slot phase z
    palette[k.toNat]'k.toNat_lt_size

/-- Sample the center of the pixel in row-major order. -/
def pixel (v : View) (phase : Float) (i : Nat) : UInt32 :=
  let x := (i % width).toUInt64.toFloat + 0.5 - width.toUInt32.toFloat / 2
  let y := height.toUInt32.toFloat / 2 - (i / width).toUInt64.toFloat - 0.5
  let cx := (v.x + v.dx * x - v.dy * y).toFloat32
  let cy := (v.y + v.dy * x + v.dx * y).toFloat32
  color phase (iterate cx cy limit.toNat 0 0 0)

/-- Render the entire image from one phase in [0,1). -/
def frame (phase : Float) : Array UInt32 :=
  let v := view phase
  Array.ofFn fun i : Fin (width * height) => pixel v phase i.val

end LeanGen.Examples.Mandelbrot.Spec
