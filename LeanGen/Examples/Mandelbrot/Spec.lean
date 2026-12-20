import LeanGen.Examples.Mandelbrot.Effects
import LeanGen.Examples.Mandelbrot.Support.Camera

/-! # Mandelbrot specification

Start at zero and iterate `z ↦ z² + c`. The escape time determines the color of
each pixel. The complete demo below owns the window lifetime, animation
and frame-rate display. -/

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

/-! ## The complete demo -/

structure Fps where
  startMs : Nat
  frames : Nat := 0
  label : String := "--.- FPS"

namespace Fps

/-- Count completed frames using the monotonic clock, including time spent
presenting the image. Round the measured rate to the nearest tenth. -/
def tick (meter : Fps) (nowMs : Nat) : Fps :=
  let elapsed := nowMs - meter.startMs
  let frames := meter.frames + 1
  if elapsed < 1000 then { meter with frames } else
    let tenths := (frames * 10000 + elapsed / 2) / elapsed
    { startMs := nowMs, label := s!"{tenths / 10}.{tenths % 10} FPS" }

end Fps

def title := s!"Mandelbrot · {width}×{height} · Q to quit"

variable {m : Type → Type} {Frame : Type}

/-- The window, time source and renderer stay fixed for the session. -/
structure Session (m : Type → Type) (Frame : Type) where
  window : Window m Frame
  nowMs : m Nat
  start : Nat
  draw : UInt64 → Frame → m Frame

structure Cursor (Frame : Type) where
  pixels : Frame
  fps : Fps

variable [Monad m]

def Session.clock (s : Session m Frame) : Clock (m UInt64) :=
  ⟨do return ((← s.nowMs) - s.start).toUInt64⟩

/-- Measure the time after presenting. Update the title only when its label changes. -/
def Session.tick (s : Session m Frame) (fps : Fps) : m Fps := do
  let next := fps.tick (← s.nowMs)
  if next.label != fps.label then s.window.setTitle s!"{title} · {next.label}"
  return next

/-- Poll before reading the animation clock. A frame can be reused once
presentation returns. -/
def Session.advance (s : Session m Frame) (c : Cursor Frame) : m (Cursor Frame ⊕ Unit) := do
  if ← s.window.shouldQuit then return .inr ()
  let ms ← s.clock.elapsedMs
  let pixels ← s.draw ms c.pixels
  s.window.present pixels
  let fps ← s.tick c.fps
  return .inl ⟨pixels, fps⟩

def Session.run (s : Session m Frame) : Cursor Frame → m Unit := repeatM s.advance

/-- The whole application, parameterized only at its effect and rendering boundaries. -/
def demoWith [MonadFinally m] (window : Window m Frame) (nowMs : m Nat)
    (draw : UInt64 → Frame → m Frame) (blank : Frame) : m Unit :=
  Window.bracket (window.create title width height) window.close fun _ => do
    let start ← nowMs
    let session : Session m Frame := { window, nowMs, start, draw }
    session.run ⟨blank, { startMs := start }⟩

/-- The sampled time is fixed for this frame. Each pixel write updates the canvas. -/
def paint (canvas : Canvas Nat UInt32 (StateM Frame Unit))
    (ms : UInt64) (pixels : Frame) : m Frame :=
  pure ((drawFrame ⟨⟨pure ms⟩, canvas⟩).run pixels).2

/-- Run Mandelbrot with any clock, window and stateful canvas. -/
def demo [MonadFinally m] (window : Window m Frame) (nowMs : m Nat)
    (canvas : Canvas Nat UInt32 (StateM Frame Unit)) (blank : Frame) : m Unit :=
  demoWith window nowMs (paint canvas) blank

end LeanGen.Examples.Mandelbrot.Spec
