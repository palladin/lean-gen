import LeanGen.CdeTop
import LeanGen.Examples.Array

set_option autoImplicit false

namespace LeanGen.Examples.SDR.StreamItFm.Kernel

variable {σ : Cde.Region} {n : Cde.Dim}

/-- Unroll the coefficients. Start with the newest product and add the rest from left to right. -/
def taps (C : Cde) (xs : C.Exp σ (.array n .f32)) (i stride : C.Exp σ .index) :
    List (C.Exp σ .f32) → Option (C.Exp σ .f32) → C.Exp σ .f32
  | [], acc => acc.getD (C.lit 0)
  | w :: ws, acc =>
    let j := C.indexMulAdd i stride (C.dim (.fixed ws.length)) (C.dim n)
    let term := C.mul w (C.getAtIndex xs j)
    taps C xs i stride ws (some (match acc with | none => term | some a => C.add a term))

/-- The tap positions are known during generation. Each coefficient becomes a
single literal in the unrolled loop body, with no runtime table lookup. -/
def firFilter (C : Cde) (weights : Array Float32) (decimation : Nat := 0)
    {σ : Cde.Region} {n cap : Cde.Dim} (xs : C.Exp σ (.array n .f32))
    (out : C.Local σ (.array cap .f32)) : C.Stm σ .u64 :=
  let stride := C.dim (.fixed (decimation + 1))
  let width := C.dim (.fixed weights.size)
  let count := if weights.isEmpty then C.index 0 else
    C.cond (C.indexLt (C.dim n) width) (C.index 0)
      (C.indexNext (C.indexDiv (C.sizeOps.distance width (C.dim n)) stride) (C.dim n))
  C.newStaticArray .f32 weights fun table =>
    let coefficients := List.ofFn (C.staticAt (σ := σ) table)
    writeArray C out count fun i => taps C xs i stride coefficients none

/-- Left and right channels occupy separate input arrays. -/
def monauralize (C : Cde)
    {σ : Cde.Region} {n m cap : Cde.Dim}
    (left : C.Exp σ (.array n .f32)) (right : C.Exp σ (.array m .f32))
    (out : C.Local σ (.array cap .f32)) : C.Stm σ .u64 :=
  writeArray C out (C.indexMin (C.dim n) (C.dim m)) fun i =>
    C.mul (C.lit 0.5) (C.add (C.getAtIndex left i) (C.getAtIndex right i))

def fmDemodulator (C : Cde) (gain : Float32)
    {σ : Cde.Region} {n cap : Cde.Dim} (xs : C.Exp σ (.array n .f32))
    (out : C.Local σ (.array cap .f32)) : C.Stm σ .u64 :=
  let count := C.sizeOps.distance (C.indexMin (C.index 1) (C.dim n)) (C.dim n)
  writeArray C out count fun i =>
    let current := C.getAtIndex xs (C.indexNext i (C.dim n))
    C.mul (C.lit gain) (C.atan (C.mul current (C.getAtIndex xs i)))

def firFilterProc (C : CdeTop) (weights : Array Float32) (decimation : Nat := 0) :
    C.Proc [.array .f32] .u64 (some .f32) :=
  C.argArray .read "xs" fun xs =>
    C.argArray .write "out" fun out =>
      firFilter C weights decimation (C.weaken xs) out

def monauralizeProc (C : CdeTop) :
    C.Proc [.array .f32, .array .f32] .u64 (some .f32) :=
  C.argArray .read "left" fun left => C.argArray .read "right" fun right =>
    C.argArray .write "out" fun out =>
      monauralize C (C.weaken left) (C.weaken right) out

def fmDemodulatorProc (C : CdeTop) (gain : Float32) :
    C.Proc [.array .f32] .u64 (some .f32) :=
  C.argArray .read "xs" fun xs =>
    C.argArray .write "out" fun out =>
      fmDemodulator C gain (C.weaken xs) out

end LeanGen.Examples.SDR.StreamItFm.Kernel
