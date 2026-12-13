import LeanGen.CdeTop
import LeanGen.Examples.Array

/-! Byte codec and adjacent group counting. Bits are represented by bytes 0 and 1. -/

set_option autoImplicit false

namespace LeanGen.Examples.Strymonas.RunLengthEncoding.Kernel

variable {σ : Cde.Region} {cap : Cde.Dim}

def encodeStep (C : Cde) (out : C.Local σ (.array cap .u8)) (pos : C.Local σ .index)
    (zeros : C.Local σ .u8) (bit : C.Exp σ .u8) : C.Stm σ .unit :=
  let flush := fun byte => C.seq (emitCell C out pos byte) (C.assign zeros (C.lit 0))
  C.if_ (C.equal bit (C.lit 1)) (flush (C.dref zeros))
    (C.if_ (C.equal (C.dref zeros) (C.lit 254)) (flush (C.lit 255))
      (C.addAssign zeros (C.lit 1)))

def encode (C : Cde)
    {σ : Cde.Region} {n cap : Cde.Dim} (bits : C.Exp σ (.array n .u8))
    (out : C.Local σ (.array cap .u8)) : C.Stm σ .u64 :=
  withOutput C out fun out pos =>
    C.withLocal (C.lit (k := .u8) 0) fun zeros =>
      C.forArray (C.weaken (C.weaken bits))
        (encodeStep C (C.weakenLocal out) (C.weakenLocal pos) zeros)

def decodeStep (C : Cde) (out : C.Local σ (.array cap .u8)) (pos : C.Local σ .index)
    (byte : C.Exp σ .u8) : C.Stm σ .unit :=
  C.seq (C.for_ (C.index 0) (C.byteIndex byte) fun _ => emitCell C out pos (C.lit 0))
    (C.if_ (C.equal byte (C.lit 255)) C.unit (emitCell C out pos (C.lit 1)))

def decode (C : Cde)
    {σ : Cde.Region} {n cap : Cde.Dim} (bytes : C.Exp σ (.array n .u8))
    (out : C.Local σ (.array cap .u8)) : C.Stm σ .u64 :=
  withOutput C out fun out pos =>
    C.forArray (C.weaken bytes) (decodeStep C out pos)

def flushGroup (C : Cde) (out : C.Local σ (.array cap .u64)) (pos : C.Local σ .index)
    (value count : C.Local σ .u64) : C.Stm σ .unit :=
  C.seq (emitCell C out pos (C.dref value)) (emitCell C out pos (C.dref count))

def countStep (C : Cde) (value count : C.Local σ .u64) (flush : C.Stm σ .unit)
    (x : C.Exp σ .u64) : C.Stm σ .unit :=
  C.if_ (C.equal x (C.dref value)) (C.addAssign count (C.lit 1))
    (C.seq flush (C.seq (C.assign value x) (C.assign count (C.lit 1))))

/-- Interleave each value with its run length. Emit the last run after the loop. -/
def apples (C : Cde)
    {σ : Cde.Region} {n cap : Cde.Dim} (xs : C.Exp σ (.array n .u64))
    (out : C.Local σ (.array cap .u64)) : C.Stm σ .u64 :=
  withOutput C out fun out pos =>
    C.if_ (C.indexLt (C.index 0) (C.dim n))
      (C.withLocal (C.getAtIndex (C.weaken xs) (C.index 0)) fun value =>
        C.withLocal (C.lit (k := .u64) 0) fun count =>
          let value := C.weakenLocal value
          let flush := flushGroup C (C.weakenLocal (C.weakenLocal out))
            (C.weakenLocal (C.weakenLocal pos)) value count
          C.seq (C.forArray (C.weaken (C.weaken (C.weaken xs)))
            (countStep C value count flush)) flush)
      C.unit

def encodeProc (C : CdeTop) :
    C.Proc [.array .u8] .u64 (some .u8) :=
  C.argArray .read "bits" fun bits =>
    C.argArray .write "out" fun out =>
      encode C (C.weaken bits) out

def decodeProc (C : CdeTop) :
    C.Proc [.array .u8] .u64 (some .u8) :=
  C.argArray .read "bytes" fun bytes =>
    C.argArray .write "out" fun out =>
      decode C (C.weaken bytes) out

def applesProc (C : CdeTop) :
    C.Proc [.array .u64] .u64 (some .u64) :=
  C.argArray .read "xs" fun xs =>
    C.argArray .write "out" fun out =>
      apples C (C.weaken xs) out

end LeanGen.Examples.Strymonas.RunLengthEncoding.Kernel
