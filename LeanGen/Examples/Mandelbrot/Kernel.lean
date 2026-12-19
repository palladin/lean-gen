import LeanGen.Cde.C32
import LeanGen.Cde.Notation
import LeanGen.CdeTop.Kernel
import LeanGen.Examples.Mandelbrot.Support.Scene
import LeanGen.Examples.Mandelbrot.Effects

/-! # Mandelbrot kernels

`Kernel.escape` and `Kernel.frame` implement the point query and the reference renderer.
`Optimized.frame` uses the same camera and groups four pixels per call to the
floating-point helper in `Support/Numeric.lean`.
-/

set_option autoImplicit false

/-! ## Reference kernel -/

namespace LeanGen.Examples.Mandelbrot.Kernel

open Cde (C32 Region)
open scoped LeanGen.Cde

variable {σ : Region} {cap : Cde.Dim}

abbrev Inner (σ : Region) := Region.local .u32 (.local .c32 σ)

abbrev ReadMs (C : Cde) (σ : Region) :=
  {t : Cde.Ty} → (C.Exp σ .u64 → C.Stm σ t) → C.Stm σ t

abbrev Surface (C : Cde) (σ : Region) :=
  Canvas (C.Exp σ .index) (C.Exp σ .u32) (C.Stm σ .unit)

structure Ctx (C : Cde) (σ : Region) where
  clock : Clock (ReadMs C σ)
  canvas : Surface C σ

/-- Each pixel write is a checked store in the caller's framebuffer. -/
def bufferCanvas (C : Cde) (out : C.Local σ (.array cap .u32)) : Surface C σ where
  putPixel i rgb := C.arraySet out (C.checkFin cap i) rgb

/-- The viewer supplies elapsed time as a scalar argument and owns the framebuffer. -/
def handlers (C : Cde) (ms : C.Exp σ .u64) (out : C.Local σ (.array cap .u32)) : Ctx C σ where
  clock := ⟨fun use => C.letL ms use⟩
  canvas := bufferCanvas C out

def phaseAt (C : Cde) (ms : C.Exp σ .u64) : C.Exp σ .f64 :=
  C.div (C.cast .f64 (C.mod ms (C.lit periodMs))) (C.lit periodMs.toFloat)

/-- The reference kernel writes while the orbit and counter are still in scope. -/
def orbitCanvas (C : Cde) (out : C.Local σ (.array cap .u32)) : Surface C (Inner σ) :=
  bufferCanvas C (C.weakenLocal (C.weakenLocal out))

/-- Run the orbit once. The result consumer can return the count alone or
use the final complex value to color a pixel and store it in the frame. -/
def orbit (C : Cde) {r : Cde.Ty} [Cde.Live σ r]
    (cx cy : C.Exp σ .f32) (budget : C.Exp σ .u32)
    (finish : C.Exp (Inner σ) .u32 → C.C32 (Inner σ) → C.Stm (Inner σ) r) : C.Stm σ r :=
  letI : Cde.Live (.local .c32 σ) r := Cde.Live.weaken
  C.newURef .c32 fun z =>
    C.newURef .u32 fun count =>
      let cell := C.weakenLocal (τ := .u32) z
      let c := C.complex (C.weaken (C.weaken cx)) (C.weaken (C.weaken cy))
      let below := C.lt (C.dref count) (C.weaken (C.weaken budget))
      let inside := C.le (C32.read cell).norm2 (C.lit 4)
      let step := (C32.read cell).letL fun v =>
        C.seq (C32.assign cell (v * v + c)) (C.incr count)
      C.seq (C.while_ (C.and below inside) step) (finish (C.dref count) (C32.read cell))

def escape (C : Cde) (cx cy : C.Exp .empty .f32) (budget : C.Exp .empty .u32) :
    C.Stm .empty .u32 :=
  orbit C cx cy budget fun n _ => C.ret n

def escapeProc : CdeTop.Kernel [.base .f32, .base .f32, .base .u32] .u32 := .of fun C =>
  C.argBase "cx" fun cx => C.argBase "cy" fun cy => C.argBase "limit" fun budget =>
    C.procBody (escape C cx cy budget)

def smooth (C : Cde) (lo hi : Float) (x : C.Exp σ .f64) : C.Exp σ .f64 :=
  let u := (x - C.lit lo) / C.lit (hi - lo)
  let f := C.cond (C.lt u (C.lit 0)) (C.lit 0) (C.cond (C.gt u (C.lit 1)) (C.lit 1) u)
  f * f * (C.lit 3 - C.lit 2 * f)

/-- Bind the center and the rotated pixel stride once per frame. -/
def withView (C : Cde) (phase : C.Exp σ .f64)
    (body : C.Exp σ .f64 → C.Exp σ .f64 → C.Exp σ .f64 → C.Exp σ .f64 → C.Stm σ .u64) :
    C.Stm σ .u64 :=
  C.letL (C.lit 6.283185307179586 * phase) fun t =>
  C.letL (C.lit 0.5 - C.lit 0.479 * C.cos t - C.lit 0.021 * C.cos (C.lit 3 * t)) fun depth =>
  C.letL (C.lit 9.635 * depth) fun z =>
  C.letL (C.lit 4.25 * C.exp (-z)) fun span =>
  C.letL (depth * (C.lit 1.43 + C.lit 1.24 * C.sin t)) fun angle =>
  C.letL (smooth C 0 1.7 z * (C.lit 1 - smooth C 2.45 4.1 z)) fun valley =>
  let x := C.lit 0.02 - C.lit 0.06 * valley - C.lit 0.048 * C.sin t * depth -
    C.lit 0.066 * smooth C 3.2 4.3 z * (C.lit 1 - smooth C 5.3 6.35 z)
  let y := C.lit (-0.031) + C.lit 0.292 * valley + C.lit 0.055 * depth +
    C.lit 0.12 * smooth C 3.3 4.7 z * (C.lit 1 - smooth C 5.25 6.3 z)
  let step := span / C.lit width.toUInt32.toFloat
  C.letL (C.lit (-0.743643887037151) + span * x) fun centerX =>
  C.letL (C.lit 0.131825904205330 + span * y) fun centerY =>
  C.letL (step * C.cos angle) fun dx =>
  C.letL (step * C.sin angle) fun dy =>
    body centerX centerY dx dy

/-- Smooth escape time selects one entry in the cyclic palette. -/
def color (C : Cde) (phase : C.Exp σ .f64) (n : C.Exp σ .u32) (z : C.C32 σ)
    (write : C.Exp σ .u32 → C.Stm σ .unit) : C.Stm σ .unit :=
  C.if_ (C.equal n (C.u32 limit)) (write (C.u32 0x030510)) <|
    C.letL (C.cast .f64 n + C.lit 1 -
      C.log (C.lit 0.5 * C.log (C.cast .f64 z.norm2)) / C.lit 0.6931471805599453) fun mu =>
      let u := C.lit 0.55 * C.log (mu / C.lit 2) + C.lit 0.019 * mu - phase + C.lit 1.85
      C.letL (C.cast .u8 (C.cast .u64 (u * C.lit 256))) fun slot =>
        write (C.staticGet (⟨palette⟩ : Cde.StaticArray .u32 256) (C.byteIndex slot))

def pixel (C : Cde) (canvas : Surface C (Inner σ))
    (phase centerX centerY dx dy : C.Exp σ .f64) (i : C.Exp σ .index) : C.Stm σ .unit :=
  let coord := fun j => C.cast .f64 (C.sizeOps.toUInt64 j)
  C.letL (coord (C.indexMod i (C.dim (.fixed width))) + C.lit 0.5 -
    C.lit (width.toUInt32.toFloat / 2)) fun x =>
  C.letL (C.lit (height.toUInt32.toFloat / 2) - coord (C.indexDiv i (C.dim (.fixed width))) -
    C.lit 0.5) fun y =>
  C.letL (C.cast .f32 (centerX + dx * x - dy * y)) fun cx =>
  C.letL (C.cast .f32 (centerY + dy * x + dx * y)) fun cy =>
    orbit C cx cy (C.u32 limit) fun n z =>
      color C (C.weaken (C.weaken phase)) n z fun rgb =>
        canvas.putPixel (C.weaken (C.weaken i)) rgb

/-- Write one packed 0x00RRGGBB word per pixel in row-major order. -/
def frame (C : Cde) (phase : C.Exp σ .f64) (out : C.Local σ (.array cap .u32)) : C.Stm σ .u64 :=
  withView C phase fun x y dx dy =>
    let size := C.dim (.fixed (width * height))
    C.seq (C.for_ (C.index 0) size (pixel C (orbitCanvas C out) phase x y dx dy))
      (C.ret (C.sizeOps.toUInt64 size))

def frameProc (C : CdeTop) : C.Proc [.base .f64] .u64 (some .u32) :=
  C.argBase "phase" fun phase =>
    C.argArray .write "pixels" fun out => frame C (C.weaken phase) out

end LeanGen.Examples.Mandelbrot.Kernel

/-! ## Optimized kernel -/

namespace LeanGen.Examples.Mandelbrot.Optimized

open scoped LeanGen.Cde

abbrev params : List CdeTop.Param :=
  [.base .f64, .base .f64, .base .f64, .base .f64, .base .f64, .base .u64]

variable {σ : Cde.Region} {cap : Cde.Dim}

def lookup (C : Cde) (slot : C.Exp σ .u64) : C.Exp σ .u32 :=
  C.cond (C.equal slot (C.lit 256)) (C.u32 0x030510)
    (C.staticGet (⟨palette⟩ : Cde.StaticArray .u32 256) (C.byteIndex (C.cast .u8 slot)))

/-- A word from the helper contains four palette indices. Read and store
them in order so a short buffer fails at precisely the original pixel. -/
def pixels (C : CdeTop.Operations) (fn : C.Symbol params .u64)
    (canvas : Kernel.Surface C σ) (phase x y dx dy : C.Exp σ .f64)
    (i : C.Exp σ .index) : C.Stm σ .unit :=
  let size := C.dim (.fixed (width * height))
  C.letL (C.sizeOps.mul i (C.index 4) size .clamp) fun j =>
  C.letL (C.call (σ := σ) fn phase x y dx dy (C.sizeOps.toUInt64 j)) fun slots =>
    C.for_ (C.index 0) (C.index 4) fun offset =>
      let shift := C.mul (C.sizeOps.toUInt64 offset) (C.lit 16)
      let slot := C.logAnd (C.bitwise .shr slots shift) (C.lit 65535)
      let pos := C.sizeOps.add j offset size .clamp
      C.letL slot fun k => canvas.putPixel pos (lookup C k)

/-- The frame has no partial group. Changing the dimensions must preserve this invariant. -/
abbrev groupCount := width * height / 4

/-- The viewer renders four adjacent pixels per iteration. The imported function
computes their palette indices. Cde does the lookups and checked writes. -/
def paint (C : CdeTop.Operations) (fn : C.Symbol params .u64)
    (canvas : Kernel.Surface C σ) (phase : C.Exp σ .f64) : C.Stm σ .u64 :=
  Kernel.withView C phase fun x y dx dy =>
    let groups := C.dim (.fixed groupCount)
    let size := C.dim (.fixed (width * height))
    C.seq (C.for_ (C.index 0) groups (pixels C fn canvas phase x y dx dy))
      (C.ret (C.sizeOps.toUInt64 size))

def frame (C : CdeTop.Operations) (fn : C.Symbol params .u64)
    (phase : C.Exp σ .f64) (out : C.Local σ (.array cap .u32)) : C.Stm σ .u64 :=
  paint C fn (Kernel.bufferCanvas C out) phase

/-- Sample the clock once, then emit the entire image through the canvas. -/
def drawFrame (C : CdeTop.Operations) (fn : C.Symbol params .u64)
    (ctx : Kernel.Ctx C σ) : C.Stm σ .u64 :=
  cde {
    let ms ← ctx.clock.elapsedMs
    let phase := Kernel.phaseAt C ms
    paint C fn ctx.canvas phase
  }

end LeanGen.Examples.Mandelbrot.Optimized
