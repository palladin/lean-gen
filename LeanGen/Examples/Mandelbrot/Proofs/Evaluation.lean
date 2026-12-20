import LeanGen.Examples.Mandelbrot.Spec
import LeanGen.Examples.Mandelbrot.Kernel
import LeanGen.Examples.Mandelbrot.Support.Numeric
import LeanGen.Semantics.Proc

/-! Record the observable effects of the specification and run both frame bodies
with the same writable Cde region and scalar inputs. -/

set_option autoImplicit false

namespace LeanGen.Examples.Mandelbrot

namespace Spec

/-- Store each clock sample with the number of pixel writes preceding it.
This retains the full interleaving and detects a late, extra or missing read. -/
structure Trace where
  samples : Array (Nat × UInt64) := #[]
  pixels : Array (Nat × UInt32) := #[]

def recordClock (ms : UInt64) : StateM Trace UInt64 := do
  modify fun s => { s with samples := s.samples.push (s.pixels.size, ms) }
  return ms

def recordPixel (i : Nat) (rgb : UInt32) : StateM Trace Unit :=
  modify fun s => { s with pixels := s.pixels.push (i, rgb) }

def recording (ms : UInt64) : Ctx (StateM Trace) where
  clock := ⟨recordClock ms⟩
  canvas := ⟨recordPixel⟩

/-- Record when the clock is sampled and where each color is written. -/
def capture (draw : Ctx (StateM Trace) → StateM Trace Unit) (ms : UInt64) : Trace :=
  ((draw (recording ms)).run {}).2

end Spec

namespace Reference
open Cde (Region Dim)

abbrev element := Cde.Ty.array (.param 0) .u32
abbrev σ := Region.local element .empty
abbrev Frame := (env : Dim.Env) → Float → (Semantics.kernelOperations env).Stm σ .u64

def dimensions (n : Nat) : Dim.Env := fun i => if i = 0 then n else 0

def source : Frame := fun env phase =>
  Kernel.frame (Semantics.kernelOperations env) (σ := σ) (fun _ => .ok phase)
    (.here (fun _ => .ok Cde.Location.fst)) (cap := .param 0)

def run (body : Frame) (phase : Float) (xs : Array UInt32) :
    Except Semantics.Fault (UInt64 × Array UInt32) :=
  (body (dimensions xs.size) phase (xs.toVector, ())).map fun y => (y.1, y.2.1.toArray)

end Reference

namespace Optimized

def scalar : Semantics.Function params .u64 :=
  fun phase x y dx dy i => .ok (Numeric.sample phase x y dx dy i)

def source : Reference.Frame := fun env phase =>
  frame (Semantics.kernelOperations env) scalar (σ := Reference.σ) (fun _ => .ok phase)
    (.here (fun _ => .ok Cde.Location.fst)) (cap := .param 0)

/-- Apply the same clock and buffer handlers as the viewer with a supplied timestamp. -/
def runKernel (ms : UInt64) (xs : Array UInt32) : Except Semantics.Fault (UInt64 × Array UInt32) :=
  let C := Semantics.kernelOperations (Reference.dimensions xs.size)
  let out : C.Local Reference.σ Reference.element := .here (fun _ => .ok Cde.Location.fst)
  let ctx := Kernel.handlers C (fun _ => .ok ms) out
  (drawFrame C scalar ctx (xs.toVector, ())).map fun y => (y.1, y.2.1.toArray)

variable {S : Type}

abbrev interpreter (initial : S) := Semantics.kernelOperationsWith (fun _ => 0) initial

/-- Run the kernel with the specification's handlers. Evaluate both pixel
arguments before invoking the canvas, preserving any expression fault. -/
def adapt (ctx : Spec.Ctx (StateM S)) (initial : S) : Kernel.Ctx (interpreter initial) .empty where
  clock := ⟨fun use s =>
    let (t, next) := ctx.clock.elapsedMs.run s
    use (fun _ => .ok t) next⟩
  canvas := ⟨fun i rgb s => do
    let pos ← i s
    let color ← rgb s
    return (ctx.canvas.putPixel pos color).run s⟩

def runWith (ctx : Spec.Ctx (StateM S)) (initial : S) : Except Semantics.Fault (UInt64 × S) :=
  drawFrame (interpreter initial) scalar (adapt ctx initial) initial

/-- Preserve faults and the kernel's reported count alongside the trace. -/
def capture (ms : UInt64) : Except Semantics.Fault (UInt64 × Spec.Trace) :=
  runWith (Spec.recording ms) {}

/-- Interpret the optimized Cde frame using the demo's sampled clock and canvas.
The caller supplies the semantics of an interpreter fault. -/
def demo {m : Type → Type} [Monad m] [MonadFinally m] {Frame : Type}
    (window : Window m Frame) (nowMs : m Nat) (canvas : Canvas Nat UInt32 (StateM Frame Unit))
    (blank : Frame) (onFault : Semantics.Fault → m Frame) : m Unit :=
  Spec.demoWith window nowMs (fun ms pixels =>
    match runWith ⟨⟨pure ms⟩, canvas⟩ pixels with
    | .ok (_, next) => pure next
    | .error e => onFault e) blank

end Optimized
end LeanGen.Examples.Mandelbrot
