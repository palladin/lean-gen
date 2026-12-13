import LeanGen.Examples.Mandelbrot.Kernel
import LeanGen.CdeTop.Projection

/-! The frame uses only the supported operations, including under the
two binders for its phase and writable storage. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

namespace LeanGen.Examples.Mandelbrot.Reference
open Cde (Region Dim)

open CdeTop Operations in
private theorem smooth_derived {A B : Operations} {R : Operations.Relation A B}
    {s : Region} {x : A.Exp s .f64} {y : B.Exp s .f64} (lo hi : Float)
    (rel : Derives R (.exp s .f64) x y) :
    Derives R (.exp s .f64) (Kernel.smooth A lo hi x) (Kernel.smooth B lo hi y) := by
  have u := Derives.div (Derives.sub rel (.lit lo)) (.lit (hi-lo))
  have f := Derives.cond (Derives.lt u (.lit 0)) (.lit 0)
    (Derives.cond (Derives.gt u (.lit 1)) (.lit 1) u)
  exact .mul (.mul f f) (.sub (.lit 3) (.mul (.lit 2) f))

open CdeTop in
local macro "derive_frame" : tactic =>
  `(tactic| (
    repeat' first
      | apply Operations.Derives.letL
      | apply smooth_derived
      | apply Operations.Derives.lit
      | apply Operations.Derives.mul
      | apply Operations.Derives.add
      | apply Operations.Derives.sub
      | apply Operations.Derives.div
      | apply Operations.Derives.neg
      | apply Operations.Derives.math
      | (apply Operations.Derives.bound
         repeat' first | assumption | apply Operations.Binding.here | apply Operations.Binding.outer
         done)
      | intro _
    all_goals cde_derivation))

open CdeTop in
theorem frame_derived (A B : Operations) (R : Operations.Relation A B)
    {n : Dim} {s : Region} (u : A.Exp s .f64) (v : B.Exp s .f64)
    (x : A.Exp s (.ptr (.array n .u32) s)) (y : B.Exp s (.ptr (.array n .u32) s)) :
    Operations.Derives ((R.bind u v).bind x y) (.stm s .u64)
      (Kernel.frame A u (.here x)) (Kernel.frame B v (.here y)) := by
  derive_frame

open CdeTop in
theorem optimized_derived (A B : Operations) (R : Operations.Relation A B)
    {f : A.Symbol Optimized.params .u64} {g : B.Symbol Optimized.params .u64}
    (call : R.symbol Optimized.params .u64 f g)
    {n : Dim} {s : Region} (u : A.Exp s .f64) (v : B.Exp s .f64)
    (x : A.Exp s (.ptr (.array n .u32) s)) (y : B.Exp s (.ptr (.array n .u32) s)) :
    Operations.Derives ((R.bind u v).bind x y) (.stm s .u64)
      (Optimized.frame A f u (.here x)) (Optimized.frame B g v (.here y)) := by
  derive_frame

open CdeTop in
theorem lower_frame (C : CdeTop) (vars : Link.Variables C.toCde) (link : Link.Bind C)
    (n : Dim) (s : Region) (sc : Link.Scope)
    (x : Link.Recorded (C.Exp s .f64)) (y : C.Exp s .f64)
    (p : Link.Recorded (C.Exp s (.ptr (.array n .u32) s))) (q : C.Exp s (.ptr (.array n .u32) s))
    (hx : ∀ i, x.lower i = y) (hp : ∀ i, p.lower i = q) :
    (Kernel.frame (Link.top C vars @link) (σ := s) (cap := n) x (.here p)).lower sc =
    Kernel.frame C y (.here q) :=
  Link.lower_binary (a := .f64) (b := .ptr (.array n .u32) s) (σ := s) (t := .u64)
    (fun A a b => Kernel.frame A a (.here b)) (fun A B R => frame_derived A B R)
    C vars @link sc x y p q hx hp

end LeanGen.Examples.Mandelbrot.Reference
