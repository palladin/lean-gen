import LeanGen.Kraken.Build
import LeanGen.Kraken.Runtime

set_option autoImplicit false

namespace LeanGen.AArch64.Build

def offset (ty : NativeType) (p i : Slot) : Build Slot := do
  load .X9 p
  load .X10 i
  emit (.ADD_s .X9 .X9 ⟨.X10, .ofNat ty.bytes.log2, .LSL⟩)
  save .X9

def read (ty : NativeType) (p : Slot) : Build Slot := do
  load .X10 p
  match ty.bytes with
  | 1 => emit32 (.LDRB .W9 (mem .X10))
  | 2 => emit32 (.LDRH .W9 (mem .X10))
  | 4 => emit32 (.LDR .W9 (.addr (mem .X10)))
  | 8 => emit (.LDR .X9 (.addr (mem .X10)))
  | _ => throw "Unsupported load width"
  save .X9

def store (ty : NativeType) (p v : Slot) : Build Unit := do
  load .X10 p
  load .X9 v
  match ty.bytes with
  | 1 => emit32 (.STRB .W9 (mem .X10))
  | 2 => emit32 (.STRH .W9 (mem .X10))
  | 4 => emit32 (.STR .W9 (mem .X10))
  | 8 => emit (.STR .X9 (mem .X10))
  | _ => throw "Unsupported store width"

def signExtend (r : XReg) (width : Nat) : Build Unit := do
  if width < 64 then emit (.SBFM (reg r) (reg r) 0 (width - 1))

def convert (src dst : Cde.Scalar) (a : Slot) : Build Slot := do
  if src == dst then return a
  if let (.int k, .int l) := (src, dst) then
    load .X9 a
    if k.isSigned && k.width < l.width then signExtend .X9 k.width
    narrow .X9 l.width
    return ← save .X9
  invoke "lean_gen_cast" #[.literal (Runtime.scalarTag src), .literal (Runtime.scalarTag dst), a]

def fp (k : Cde.Scalar) (op : Runtime.FloatOp) (a b : Slot) : Build Slot :=
  invoke (if k == .f32 then "lean_gen_f32" else "lean_gen_f64") #[.literal op.tag, a, b]

inductive Binary where
  | add | sub | mul | udiv | sdiv | urem | and | or | xor

/-- SDIV/UDIV yield zero at divisor zero. The multiply-subtract consequently
returns the dividend for remainder by zero, as required by the source semantics. -/
def binaryCore (width : Nat) (op : Binary) : Build Unit := do
  match op with
  | .add => emit (.ADD_s .X9 .X9 (shift .X10))
  | .sub => emit (.SUB_s .X9 .X9 (shift .X10))
  | .mul => emit (.MADD .X9 .X9 .X10 .XZR)
  | .udiv => emit (.UDIV .X9 .X9 .X10)
  | .sdiv =>
    signExtend .X9 width
    signExtend .X10 width
    emit (.SDIV .X9 .X9 .X10)
  | .urem =>
    emit (.UDIV .X11 .X9 .X10)
    emit (.MSUB .X9 .X11 .X10 .X9)
  | .and => emit (.AND_s .X9 .X9 (shift .X10))
  | .or => emit (.ORR_s .X9 .X9 (shift .X10))
  | .xor => emit (.EOR_s .X9 .X9 (shift .X10))

def bin (ty : NativeType) (op : Binary) (a b : Slot) : Build Slot := do
  load .X9 a
  load .X10 b
  let width := ty.bytes * 8
  binaryCore width op
  narrow .X9 width
  save .X9

def compareCore (ty : NativeType) (cond : CondCode) : Build Unit := do
  if cond == .LT || cond == .GT then
    signExtend .X9 (ty.bytes * 8)
    signExtend .X10 (ty.bytes * 8)
  emit (.SUBS_s .XZR .X9 (shift .X10))
  emit (.CSINC .X9 .XZR .XZR cond.invert)

def cmp (ty : NativeType) (cond : CondCode) (a b : Slot) : Build Slot := do
  load .X9 a
  load .X10 b
  compareCore ty cond
  save .X9

end LeanGen.AArch64.Build
