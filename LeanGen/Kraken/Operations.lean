import LeanGen.Kraken.Build
import LeanGen.Kraken.Runtime

set_option autoImplicit false

namespace LeanGen.AArch64.Build

def offset (ty : NativeType) (p i : Slot) : Build Slot := do
  load .X9 p
  load .X10 i
  emit (.ADD_s .X9 .X9 ⟨.X10, .ofNat ty.bytes.log2, .LSL⟩)
  save .X9

/-- A scaled load/store has a 12-bit unsigned offset in units of its access width. -/
def directOffset (ty : NativeType) : Slot → Option Nat
  | .address off => if off % ty.bytes = 0 ∧ off < 4096 * ty.bytes then some off else none
  | _ => none

def addressBase : Option Nat → RegOrSp .W64
  | some _ => .SP
  | none => .X10

def prepareAddress (p : Slot) : Option Nat → Build Unit
  | some _ => pure ()
  | none => load .X10 p

def read (ty : NativeType) (p : Slot) : Build Slot := do
  let off := directOffset ty p
  prepareAddress p off
  match ty.bytes with
  | 1 => emit32 (.LDRB .W9 (mem (addressBase off) (off.getD 0)))
  | 2 => emit32 (.LDRH .W9 (mem (addressBase off) (off.getD 0)))
  | 4 => emit32 (.LDR .W9 (.addr (mem (addressBase off) (off.getD 0))))
  | 8 => emit (.LDR .X9 (.addr (mem (addressBase off) (off.getD 0))))
  | _ => throw "Unsupported load width"
  save .X9

def store (ty : NativeType) (p v : Slot) : Build Unit := do
  let off := directOffset ty p
  prepareAddress p off
  load .X9 v
  match ty.bytes with
  | 1 => emit32 (.STRB .W9 (mem (addressBase off) (off.getD 0)))
  | 2 => emit32 (.STRH .W9 (mem (addressBase off) (off.getD 0)))
  | 4 => emit32 (.STR .W9 (mem (addressBase off) (off.getD 0)))
  | 8 => emit (.STR .X9 (mem (addressBase off) (off.getD 0)))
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

export LeanGen.Native (Binary)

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
  | .srem =>
    signExtend .X9 width
    signExtend .X10 width
    emit (.SDIV .X11 .X9 .X10)
    emit (.MSUB .X9 .X11 .X10 .X9)
  | .urem =>
    emit (.UDIV .X11 .X9 .X10)
    emit (.MSUB .X9 .X11 .X10 .X9)
  | .and => emit (.AND_s .X9 .X9 (shift .X10))
  | .or => emit (.ORR_s .X9 .X9 (shift .X10))
  | .xor => emit (.EOR_s .X9 .X9 (shift .X10))
  | .shl => emit (.LSLV .X9 .X9 .X10)
  | .shr => emit (.LSRV .X9 .X9 .X10)
  | .sar => emit (.ASRV .X9 .X9 .X10)

def wideBin (ty : NativeType) (op : Binary) (a b : Slot) : Build Slot := do
  load .X9 a
  load .X10 b
  let width := ty.bytes * 8
  binaryCore width op
  narrow .X9 width
  save .X9

/-- These operations commute with truncation to 32 bits. Division and
remainder still need the full operand preparation in `wideBin`. -/
def wordOp? : Binary → Option (Operation .W32)
  | .add => some (.ADD_s .W9 .W9 ⟨.W10, 0, .LSL⟩)
  | .sub => some (.SUB_s .W9 .W9 ⟨.W10, 0, .LSL⟩)
  | .mul => some (.MADD .W9 .W9 .W10 .WZR)
  | .and => some (.AND_s .W9 .W9 ⟨.W10, 0, .LSL⟩)
  | .or => some (.ORR_s .W9 .W9 ⟨.W10, 0, .LSL⟩)
  | .xor => some (.EOR_s .W9 .W9 ⟨.W10, 0, .LSL⟩)
  | _ => none

def registerBin (ty : NativeType) (op : Binary) (a b : Slot) : Build Slot := do
  if ty.bytes = 4 then
    if let some inst := wordOp? op then
      load .X9 a
      load .X10 b
      emit32 inst
      return ← save .X9
  wideBin ty op a b

/-- A 32-bit destination clears the upper half without a second instruction. -/
def addImmediate (ty : NativeType) (sub : Bool) (n : Nat) : Build Unit := do
  if ty.bytes = 4 then
    emit32 (if sub then .SUB_e .W9 .W9 (Int64.ofNat n) else .ADD_e .W9 .W9 (Int64.ofNat n))
  else
    emit (if sub then .SUB_e .X9 .X9 (Int64.ofNat n) else .ADD_e .X9 .X9 (Int64.ofNat n))
    narrow .X9 (ty.bytes * 8)

def immediateBin (ty : NativeType) (sub : Bool) (a : Slot) (n : Nat) : Build Slot := do
  load .X9 a
  addImmediate ty sub n
  save .X9

def bin (ty : NativeType) (op : Binary) (a b : Slot) : Build Slot :=
  match op, b with
  | .add, .literal n => if n < 4096 then immediateBin ty false a n else registerBin ty op a b
  | .sub, .literal n => if n < 4096 then immediateBin ty true a n else registerBin ty op a b
  | _, _ => registerBin ty op a b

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
