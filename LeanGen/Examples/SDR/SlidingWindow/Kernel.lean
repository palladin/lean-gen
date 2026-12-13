import LeanGen.CdeTop
import LeanGen.Examples.Array

set_option autoImplicit false

namespace LeanGen.Examples.SDR.SlidingWindow.Kernel

variable {σ : Cde.Region} {n cap : Cde.Dim} {k : Cde.Scalar}

/-- Unroll a fixed-width window at generation time, widening each sample before addition. -/
def windowSum (C : Cde) (xs : C.Exp σ (.array n .i32)) :
    Nat → C.Exp σ .index → C.Exp σ .i64
  | 0, _ => C.lit 0
  | w + 1, i =>
    let j := C.sizeOps.add i (C.dim (.fixed w)) (C.dim n)
    C.add (windowSum C xs w i) (C.cast .i64 (C.getAtIndex xs j))

def averages (C : Cde) (width : USize) (_ : 0 < width.toNat := by first | assumption | simp)
    {σ : Cde.Region} {n cap : Cde.Dim} (xs : C.Exp σ (.array n .i32))
    (out : C.Local σ (.array cap .f64)) : C.Stm σ .u64 :=
  let skip := C.index (width.toNat - 1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) width.toNat_lt_size)
  let count := C.sizeOps.distance (C.indexMin skip (C.dim n)) (C.dim n)
  writeArray C out count fun i =>
    C.div (C.cast .f64 (windowSum C xs width.toNat i)) (C.lit width.toNat.toFloat)

def isOdd (C : Cde) (x : C.Exp σ .i32) : C.Exp σ .bool :=
  C.and (C.gt x (C.lit 0)) (C.equal (C.modConst (C.cast .u32 x) 2 (by decide)) (C.lit 1))

def mean3 (C : Cde) (a b x : C.Exp σ .i32) : C.Exp σ .f64 :=
  let total := C.add (C.cast .i64 a) (C.add (C.cast .i64 b) (C.cast .i64 x))
  C.div (C.cast .f64 total) (C.lit 3)

/-- Signed remainder is 1 only for positive odd samples. Zero is therefore an
unambiguous marker for an empty position in the two-sample history. -/
def oddStep (C : Cde) (out : C.Local σ (.array cap (.scalar k))) (pos : C.Local σ .index)
    (older newer : C.Local σ .i32)
    (finish : C.Exp σ .index → C.Exp σ .f64 → C.Exp σ (.scalar k))
    (x : C.Exp σ .i32) : C.Stm σ .unit :=
  let mean := mean3 C (C.dref older) (C.dref newer) x
  let index := C.indexNext (C.dref pos) (C.dim cap)
  C.if_ (isOdd C x)
    (C.seq (C.if_ (C.equal (C.dref older) (C.lit 0)) C.unit
      (emitCell C out pos (finish index mean)))
      (C.seq (C.assign older (C.dref newer)) (C.assign newer x)))
    C.unit

def oddWindows (C : Cde) (xs : C.Exp σ (.array n .i32)) (out : C.Local σ (.array cap (.scalar k)))
    (finish : {τ : Cde.Region} → C.Exp τ .index → C.Exp τ .f64 → C.Exp τ (.scalar k)) :
    C.Stm σ .u64 :=
  withOutput C out fun out pos =>
    C.withLocal (C.lit (k := .i32) 0) fun older =>
      C.withLocal (C.lit (k := .i32) 0) fun newer =>
        C.forArray (C.weaken (C.weaken (C.weaken xs)))
          (oddStep C (C.weakenLocal (C.weakenLocal out)) (C.weakenLocal (C.weakenLocal pos))
            (C.weakenLocal older) newer finish)

/-- The one-based index is implicit in each result's position. -/
def scaledOdd (C : Cde)
    {σ : Cde.Region} {n cap : Cde.Dim} (xs : C.Exp σ (.array n .i32))
    (out : C.Local σ (.array cap .f64)) : C.Stm σ .u64 :=
  oddWindows C xs out fun _ mean => C.mul mean (C.lit 3)

def indexedOdd (C : Cde)
    {σ : Cde.Region} {n cap : Cde.Dim} (xs : C.Exp σ (.array n .i32))
    (out : C.Local σ (.array cap .i64)) : C.Stm σ .u64 :=
  oddWindows C xs out fun index mean =>
    C.add (C.mul (C.lit 100) (C.cast .i64 (C.sizeOps.toUInt64 index))) (C.cast .i64 mean)

def averagesProc (C : CdeTop) (width : USize) (hw : 0 < width.toNat := by first | assumption | simp) :
    C.Proc [.array .i32] .u64 (some .f64) :=
  C.argArray .read "xs" fun xs =>
    C.argArray .write "out" fun out =>
      averages C width hw (C.weaken xs) out

def scaledOddProc (C : CdeTop) :
    C.Proc [.array .i32] .u64 (some .f64) :=
  C.argArray .read "xs" fun xs =>
    C.argArray .write "out" fun out =>
      scaledOdd C (C.weaken xs) out

def indexedOddProc (C : CdeTop) :
    C.Proc [.array .i32] .u64 (some .i64) :=
  C.argArray .read "xs" fun xs =>
    C.argArray .write "out" fun out =>
      indexedOdd C (C.weaken xs) out

end LeanGen.Examples.SDR.SlidingWindow.Kernel
