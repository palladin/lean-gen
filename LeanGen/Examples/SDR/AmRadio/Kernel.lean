import LeanGen.CdeTop
import LeanGen.Examples.Array

set_option autoImplicit false

namespace LeanGen.Examples.SDR.AmRadio.Kernel

open scoped LeanGen.Cde

/-- Repeat each input sample a fixed number of times. -/
def upsample (C : Cde) (factor : USize)
    {σ : Cde.Region} {n cap : Cde.Dim} (xs : C.Exp σ (.array n .f32))
    (out : C.Local σ (.array cap .f32)) : C.Stm σ .u64 :=
  let rate := C.index factor.toNat factor.toNat_lt_size
  writeArray C out (C.sizeOps.mul (C.dim n) rate (C.dim cap)) fun i =>
    C.getAtIndex xs (C.indexDiv i rate)

/-- The last sample of each full group has offset `factor - 1`. -/
def selectLast (C : Cde) (factor : USize) {σ : Cde.Region} {n cap : Cde.Dim}
    (xs : C.Exp σ (.array n .f32)) (out : C.Local σ (.array cap .f32))
    (f : C.Exp σ .f32 → C.Exp σ .f32) : C.Stm σ .u64 :=
  let rate := C.index factor.toNat factor.toNat_lt_size
  let offset := C.index (factor.toNat - 1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) factor.toNat_lt_size)
  writeArray C out (C.indexDiv (C.dim n) rate) fun i =>
    f (C.getAtIndex xs (C.indexMulAdd i rate offset (C.dim n)))

def decimate (C : Cde) (factor : USize)
    {σ : Cde.Region} {n cap : Cde.Dim} (xs : C.Exp σ (.array n .f32))
    (out : C.Local σ (.array cap .f32)) : C.Stm σ .u64 :=
  selectLast C factor xs out id

/-- Fuse upsampling and modulation, stopping when either signal runs out. -/
def amModulate (C : Cde) (factor : USize) (mu : Float32)
    {σ : Cde.Region} {n m cap : Cde.Dim}
    (message : C.Exp σ (.array n .f32)) (carrier : C.Exp σ (.array m .f32))
    (out : C.Local σ (.array cap .f32)) : C.Stm σ .u64 :=
  let rate := C.index factor.toNat factor.toNat_lt_size
  writeArray C out (C.indexProductUpTo (C.dim n) rate (C.dim m)) fun i =>
    let sample := C.getAtIndex message (C.indexDiv i rate)
    (C.lit 1 + C.lit mu * sample) * C.getAtIndex carrier i

def demodulate (C : Cde) (factor : USize)
    {σ : Cde.Region} {n cap : Cde.Dim} (xs : C.Exp σ (.array n .f32))
    (out : C.Local σ (.array cap .f32)) : C.Stm σ .u64 :=
  selectLast C factor xs out fun x => C.cond (C.gt x (C.lit 0)) x (C.lit 0)

def upsampleProc (C : CdeTop) (factor : USize) :
    C.Proc [.array .f32] .u64 (some .f32) :=
  C.argArray .read "xs" fun xs =>
    C.argArray .write "out" fun out =>
      upsample C factor (C.weaken xs) out

def decimateProc (C : CdeTop) (factor : USize) :
    C.Proc [.array .f32] .u64 (some .f32) :=
  C.argArray .read "xs" fun xs =>
    C.argArray .write "out" fun out =>
      decimate C factor (C.weaken xs) out

def amModulateProc (C : CdeTop) (factor : USize) (mu : Float32) :
    C.Proc [.array .f32, .array .f32] .u64 (some .f32) :=
  C.argArray .read "message" fun message => C.argArray .read "carrier" fun carrier =>
    C.argArray .write "out" fun out =>
      amModulate C factor mu (C.weaken message) (C.weaken carrier) out

def demodulateProc (C : CdeTop) (factor : USize) :
    C.Proc [.array .f32] .u64 (some .f32) :=
  C.argArray .read "xs" fun xs =>
    C.argArray .write "out" fun out =>
      demodulate C factor (C.weaken xs) out

end LeanGen.Examples.SDR.AmRadio.Kernel
