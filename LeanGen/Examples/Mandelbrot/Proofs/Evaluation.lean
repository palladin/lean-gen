import LeanGen.Examples.Mandelbrot.Kernel
import LeanGen.Examples.Mandelbrot.Support.Numeric
import LeanGen.Semantics.Proc

/-! The two frame bodies share the same writable Cde region and scalar inputs. -/

set_option autoImplicit false

namespace LeanGen.Examples.Mandelbrot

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

end Optimized
end LeanGen.Examples.Mandelbrot
