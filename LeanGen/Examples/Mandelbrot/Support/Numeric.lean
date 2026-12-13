import LeanGen.Examples.Mandelbrot.Support.Scene

/-! Floating-point helper for the optimized Cde kernel. The helper has
no memory arguments. It returns four palette indices in one word.
An index of 256 denotes the interior. -/

set_option autoImplicit false

namespace LeanGen.Examples.Mandelbrot.Numeric

@[inline] def shade (phase : Float) (n : UInt32) (r2 : Float32) : UInt64 :=
  if n == limit then 256 else
    let mu := n.toFloat + 1 - (0.5 * r2.toFloat.log).log / 0.6931471805599453
    let u := 0.55 * (mu / 2).log + 0.019 * mu - phase + 1.85
    (u * 256).toUInt64.toUInt8.toUInt64

@[inline] def inside (r2 : Float32) : Bool := r2 < 4 || r2 == 4

/-- Keep the orbit in scalar arguments. Each iteration shares the two
squares between the escape test and the next real component. -/
def orbit (phase : Float) (cx cy : Float32) : Nat → Float32 → Float32 → UInt32 → UInt64
  | 0, x, y, n => shade phase n (x * x + y * y)
  | fuel + 1, x, y, n =>
    let xx := x * x
    let yy := y * y
    let r2 := xx + yy
    if inside r2 then
      orbit phase cx cy fuel (xx - yy + cx) (x * y + y * x + cy) (n + 1)
    else shade phase n r2

@[inline] def pack (a b : UInt64) : UInt64 :=
  a ||| (b <<< 16)

/-- Advance two independent orbits while both are inside the disk. When
either escapes, finish each orbit with the remaining budget. -/
def pair (phase : Float) (cx0 cy0 cx1 cy1 : Float32) :
    Nat → Float32 → Float32 → Float32 → Float32 → UInt32 → UInt64
  | 0, x, y, u, v, n => pack (shade phase n (x * x + y * y)) (shade phase n (u * u + v * v))
  | fuel + 1, x, y, u, v, n =>
    let xx := x * x
    let yy := y * y
    let uu := u * u
    let vv := v * v
    let a := xx + yy
    let b := uu + vv
    if inside a && inside b then
      pair phase cx0 cy0 cx1 cy1 fuel (xx - yy + cx0) (x * y + y * x + cy0)
        (uu - vv + cx1) (u * v + v * u + cy1) (n + 1)
    else
      pack (orbit phase cx0 cy0 (fuel + 1) x y n) (orbit phase cx1 cy1 (fuel + 1) u v n)

/-- Share the loop counter across four pixels until the first escape, then
split into two pairs. The four 16-bit fields are in increasing pixel order. -/
def four (phase : Float) (cx0 cy0 cx1 cy1 cx2 cy2 cx3 cy3 : Float32) :
    Nat → Float32 → Float32 → Float32 → Float32 → Float32 → Float32 → Float32 → Float32 → UInt32 → UInt64
  | 0, x, y, u, v, p, q, r, s, n =>
    pair phase cx0 cy0 cx1 cy1 0 x y u v n ||| (pair phase cx2 cy2 cx3 cy3 0 p q r s n <<< 32)
  | fuel + 1, x, y, u, v, p, q, r, s, n =>
    let xx := x * x
    let yy := y * y
    let uu := u * u
    let vv := v * v
    let pp := p * p
    let qq := q * q
    let rr := r * r
    let ss := s * s
    let a := xx + yy
    let b := uu + vv
    let c := pp + qq
    let d := rr + ss
    if (inside a && inside b) && (inside c && inside d) then
      four phase cx0 cy0 cx1 cy1 cx2 cy2 cx3 cy3 fuel (xx - yy + cx0) (x * y + y * x + cy0)
        (uu - vv + cx1) (u * v + v * u + cy1) (pp - qq + cx2) (p * q + q * p + cy2)
        (rr - ss + cx3) (r * s + s * r + cy3) (n + 1)
    else
      pair phase cx0 cy0 cx1 cy1 (fuel + 1) x y u v n |||
        (pair phase cx2 cy2 cx3 cy3 (fuel + 1) p q r s n <<< 32)

/-- Convert a row-major index to a sample location. Only the final coordinates
are rounded to binary32, just as in the reference kernel. -/
@[inline] def point (centerX centerY dx dy : Float) (i : Nat) : Float32 × Float32 :=
  let x := (i % width).toUInt64.toFloat + 0.5 - width.toUInt32.toFloat / 2
  let y := height.toUInt32.toFloat / 2 - (i / width).toUInt64.toFloat - 0.5
  ((centerX + dx * x - dy * y).toFloat32, (centerY + dy * x + dx * y).toFloat32)

/-- Return the four palette indices starting at pixel `i`, lowest field first. -/
def sample (phase centerX centerY dx dy : Float) (i : UInt64) : UInt64 :=
  let a := point centerX centerY dx dy i.toNat
  let b := point centerX centerY dx dy (i.toNat + 1)
  let c := point centerX centerY dx dy (i.toNat + 2)
  let d := point centerX centerY dx dy (i.toNat + 3)
  four phase a.1 a.2 b.1 b.2 c.1 c.2 d.1 d.2 limit.toNat 0 0 0 0 0 0 0 0 0

/-- The native word ABI passes binary64 parameters as their bit patterns. -/
@[export mandelbrot_sample]
def words (phase x y dx dy i : UInt64) : UInt64 :=
  sample (Float.ofBits phase) (Float.ofBits x) (Float.ofBits y) (Float.ofBits dx)
    (Float.ofBits dy) i

end LeanGen.Examples.Mandelbrot.Numeric
