import LeanGen.Examples.Mandelbrot.Effects
import LeanGen.Examples.Mandelbrot.Support.Camera

/-! # Mandelbrot specification

Start at zero and iterate `z ↦ z² + c`. The escape time determines the color of
each pixel. A frame uses one camera view and one reading of the clock. -/

set_option autoImplicit false

namespace LeanGen.Examples.Mandelbrot.Spec

/-- Each real operation in the orbit rounds to binary32. -/
structure Complex where
  re : Float32
  im : Float32

instance : Add Complex where
  add z w := ⟨z.re + w.re, z.im + w.im⟩

instance : Mul Complex where
  mul z w := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

def Complex.normSq (z : Complex) : Float32 := z.re * z.re + z.im * z.im

/-- Include the boundary at radius two. NaNs fail both comparisons. -/
def Complex.inDisk (z : Complex) : Bool :=
  let r2 := z.normSq
  r2 < 4 || r2 == 4

structure Orbit where
  count : UInt32
  z : Complex

/-- Stop at the first escape or when the budget runs out. -/
def iterate (c : Complex) : Nat → Orbit → Orbit
  | 0, state => state
  | remaining + 1, state =>
    let z := state.z
    if z.inDisk then iterate c remaining ⟨state.count + 1, z * z + c⟩ else state

def orbit (c : Complex) (budget : UInt32) : Orbit :=
  iterate c budget.toNat ⟨0, ⟨0, 0⟩⟩

def escape (cx cy : Float32) (budget : UInt32) : UInt32 :=
  (orbit ⟨cx, cy⟩ budget).count

/-- Use a fractional escape time to blend colors smoothly as the palette cycles. -/
def slot (phase : Float) (state : Orbit) : UInt8 :=
  let logRadius := 0.5 * state.z.normSq.toFloat.log
  let mu := state.count.toFloat + 1 - logRadius.log / 0.6931471805599453
  let u := 0.55 * (mu / 2).log + 0.019 * mu - phase + 1.85
  (u * 256).toUInt64.toUInt8

/-- All points reaching the iteration limit get the same dark color. -/
def color (phase : Float) (state : Orbit) : UInt32 :=
  if state.count == limit then 0x030510 else
    let k := slot phase state
    palette[k.toNat]'k.toNat_lt_size

/-- Map a pixel center to the complex plane in row-major order. -/
def View.point (v : View) (i : Nat) : Complex :=
  let x := (i % width).toUInt64.toFloat + 0.5 - width.toUInt32.toFloat / 2
  let y := height.toUInt32.toFloat / 2 - (i / width).toUInt64.toFloat - 0.5
  ⟨(v.x + v.dx * x - v.dy * y).toFloat32, (v.y + v.dy * x + v.dx * y).toFloat32⟩

def pixel (v : View) (phase : Float) (i : Nat) : UInt32 :=
  color phase (orbit (v.point i) limit)

def frame (phase : Float) : Array UInt32 :=
  let v := view phase
  Array.ofFn fun i : Fin (width * height) => pixel v phase i.val

def phaseAt (ms : UInt64) : Float :=
  (ms % periodMs).toFloat / periodMs.toFloat

structure Ctx (m : Type → Type) where
  clock : Clock (m UInt64)
  canvas : Canvas Nat UInt32 (m Unit)

/-- Read the clock once and draw the frame in pixel order. -/
def drawFrame {m : Type → Type} [Monad m] (ctx : Ctx m) : m Unit := do
  let ms ← ctx.clock.elapsedMs
  let image := frame (phaseAt ms)
  forM image.zipIdx fun (rgb, i) => ctx.canvas.putPixel i rgb

end LeanGen.Examples.Mandelbrot.Spec
