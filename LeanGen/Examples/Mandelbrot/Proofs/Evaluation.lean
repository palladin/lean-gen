import LeanGen.Examples.Mandelbrot.Spec
import LeanGen.Examples.Mandelbrot.Kernel
import LeanGen.Examples.Mandelbrot.Support.Numeric
import LeanGen.Semantics.Proc

/-! Record the observable effects of the specification and run both frame bodies
with the same writable Cde region and scalar inputs. -/

set_option autoImplicit false

namespace LeanGen.Examples.Mandelbrot

namespace Spec

structure Trace where
  clockReads : Nat := 0
  pixels : Array (Nat × UInt32) := #[]

def recordPixel (i : Nat) (rgb : UInt32) : StateM Trace Unit :=
  modify fun s => { s with pixels := s.pixels.push (i, rgb) }

/-- Count clock reads and retain every write, including its destination. -/
def capture (draw : Ctx (StateM Trace) → StateM Trace Unit) (ms : UInt64) : Trace :=
  let ctx : Ctx (StateM Trace) := {
    clock := ⟨do
      modify fun s => { s with clockReads := s.clockReads + 1 }
      return ms⟩
    canvas := ⟨recordPixel⟩
  }
  ((draw ctx).run {}).2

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

end Optimized
end LeanGen.Examples.Mandelbrot
