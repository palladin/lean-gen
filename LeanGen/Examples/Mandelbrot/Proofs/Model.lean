import LeanGen.Examples.Mandelbrot.Proofs.Derivation
import LeanGen.Examples.Mandelbrot.Support.Native
import LeanGen.Examples.Mandelbrot.Support.Numeric
import LeanGen.Semantics.Proc

/-! Common frame contract for both Kraken instruction sets. The scalar
phase, array length and pointer occupy the first three ABI words. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 540000

namespace LeanGen.Examples.Mandelbrot.Reference
open Cde (Region Dim)

abbrev element := Cde.Ty.array (.param 0) .u32
abbrev σ := Region.local element .empty

variable {g : Native.Generator}

/-- Both renderers use the same frame ABI. Each may import typed scalar
computations. An import has to satisfy its machine call contract. -/
structure Model (g : Native.Generator) where
  source : (env : Dim.Env) → Float → (Semantics.kernelOperations env).Stm σ .u64
  target : g.target.Stm σ .u64
  symbols : (env : Dim.Env) → (ps : List CdeTop.Param) → (k : Cde.Scalar) →
    (Semantics.kernelOperations env).Symbol ps k → g.target.Symbol ps k → Prop

def imports (p : Model g) (env : Dim.Env) : CdeTop.Operations.Relation
    (Semantics.kernelOperations env) g.target.toOperations where
  exp _ _ _ _ := False
  stm _ _ _ _ := False
  proc _ _ _ _ := False
  symbol := p.symbols env

def vars (p : Model g) (env : Dim.Env) (phase : Float) :=
  ((imports p env).bind (σ := σ) (t := .f64) (fun _ => .ok phase) ⟨pure (.stack 0)⟩).bind
    (σ := σ) (t := .ptr element σ) (fun _ => .ok .fst) ⟨pure (.stack 16)⟩

def Derived (p : Model g) : Prop :=
  ∀ {env} (phase : Float),
    CdeTop.Operations.Derives (vars p env phase) (.stm σ .u64) (p.source env phase) p.target

def reference (g : Native.Generator) : Model g where
  source env phase :=
    Kernel.frame (Semantics.kernelOperations env) (σ := σ) (fun _ => .ok phase)
      (.here (fun _ => .ok Cde.Location.fst)) (cap := .param 0)
  target :=
    Kernel.frame g.target (σ := σ) ⟨pure (.stack 0)⟩
      (.here ⟨pure (.stack 16)⟩) (cap := .param 0)
  symbols _ _ _ _ _ := False

theorem derived : Derived (reference g) :=
  fun _ => frame_derived _ _ (imports (reference g) _) _ _ _ _

def dimensions (n : Nat) : Dim.Env := fun i => if i = 0 then n else 0

def eval (p : Model g) (phase : Float) (xs : Array UInt32) :
    Except Semantics.Fault (UInt64 × Array UInt32) :=
  (p.source (dimensions xs.size) phase (xs.toVector, ())).map fun y => (y.1, y.2.1.toArray)

abbrev Body := (C : Cde) → {s : Region} → {cap : Dim} →
    C.Exp s .f64 → C.Local s (.array cap .u32) → C.Stm s .u64

private def proc (body : Body) (C : CdeTop) : C.Proc [.base .f64] .u64 (some .u32) :=
  C.argBase "phase" fun phase =>
    C.argArray .write "pixels" fun out => body C (C.weaken phase) out

open CdeTop in
private theorem project_body (g : Native.Generator) (body : Body)
    (step : ∀ (x : g.target.Exp .empty .f64) (n : Dim)
      (y : g.target.Exp (.local (.array n .u32) .empty)
        (.ptr (.array n .u32) (.local (.array n .u32) .empty))),
      (body g.top (cap := n) (g.top.weaken (Link.bound 0 x))
        (.here (Link.bound 1 y))).lower {level := 2, arrays := 1} =
          body g.target (g.target.weaken x) (.here y)) :
    (proc body g.top).lower {} = proc body g.target := by
  let bind (f : (x : g.target.Exp .empty .f64) → (n : Dim) →
      g.target.Exp (.local (.array n .u32) .empty)
        (.ptr (.array n .u32) (.local (.array n .u32) .empty)) →
      g.target.Stm (.local (.array n .u32) .empty) .u64) :=
    (⟨do
      let x ← g.parameter (.scalar .f64)
      let length ← g.parameter .size
      let ptr ← g.parameter .ptr
      let slot := (← get).dimensions.size
      modify fun s => { s with dimensions := s.dimensions.push length }
      g.result (f ⟨pure x⟩ (.param slot) ⟨pure ptr⟩).run⟩ :
        g.Procedure [.base .f64] .u64 (some .u32))
  let lhs := fun (x : g.target.Exp .empty .f64) (n : Dim)
      (y : g.target.Exp (.local (.array n .u32) .empty)
        (.ptr (.array n .u32) (.local (.array n .u32) .empty))) =>
    (body g.top (cap := n) (g.top.weaken (Link.bound 0 x))
      (.here (Link.bound 1 y))).lower {level := 2, arrays := 1}
  let rhs := fun (x : g.target.Exp .empty .f64) (n : Dim)
      (y : g.target.Exp (.local (.array n .u32) .empty)
        (.ptr (.array n .u32) (.local (.array n .u32) .empty))) =>
    body g.target (g.target.weaken x) (.here y)
  have h : lhs = rhs := funext fun x => funext fun n => funext fun y => step x n y
  have eq := congrArg bind h
  exact eq

theorem project (g : Native.Generator) :
    (Kernel.frameProc g.top).lower {} = Kernel.frameProc g.target :=
  project_body g (fun C => Kernel.frame C) fun x n y =>
    lower_frame g.target g.variables (@Native.Generator.interpret g)
      n _ _ (g.top.weaken (CdeTop.Link.bound 0 x)) (g.target.weaken x)
      (CdeTop.Link.bound 1 y) y (fun _ => rfl) (fun _ => rfl)

end LeanGen.Examples.Mandelbrot.Reference

namespace LeanGen.Examples.Mandelbrot.Optimized
open Reference (σ)
open Cde (Dim)

def scalar : Semantics.Function params .u64 :=
  fun phase x y dx dy i => .ok (Numeric.sample phase x y dx dy i)

inductive Import (g : Native.Generator) (env : Dim.Env) : (ps : List CdeTop.Param) → (k : Cde.Scalar) →
    (Semantics.kernelOperations env).Symbol ps k → g.target.Symbol ps k → Prop
  | sampleCall : Import g env params .u64 scalar (sample g)

def model (g : Native.Generator) : Reference.Model g where
  source env phase :=
    frame (Semantics.kernelOperations env) scalar (σ := σ) (fun _ => .ok phase)
      (.here (fun _ => .ok Cde.Location.fst)) (cap := .param 0)
  target :=
    frame g.target (sample g) (σ := σ) ⟨pure (.stack 0)⟩
      (.here ⟨pure (.stack 16)⟩) (cap := .param 0)
  symbols := Import g

theorem derived {g : Native.Generator} : Reference.Derived (model g) :=
  fun _ => Reference.optimized_derived _ _ (Reference.imports (model g) _) Import.sampleCall _ _ _ _

end LeanGen.Examples.Mandelbrot.Optimized
