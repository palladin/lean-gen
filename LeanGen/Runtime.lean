import LeanGen.Cde.Scalar

/-! Lean runtime for the Cde floating-point operations and casts.
These external functions take and return raw bits in integer argument registers. -/

set_option autoImplicit false

namespace LeanGen.Runtime

def scalarTag : Cde.Scalar → Nat
  | .u8 => 0 | .u16 => 1 | .u32 => 2 | .u64 => 3
  | .i8 => 4 | .i16 => 5 | .i32 => 6 | .i64 => 7
  | .f32 => 8 | .f64 => 9

private def scalar (tag : UInt64) : Cde.Scalar :=
  match tag with
  | 0 => .u8 | 1 => .u16 | 2 => .u32 | 3 => .u64
  | 4 => .i8 | 5 => .i16 | 6 => .i32 | 7 => .i64
  | 8 => .f32 | _ => .f64

@[export lean_gen_cast]
def cast (src dst x : UInt64) : UInt64 :=
  let a := scalar src
  let b := scalar dst
  (b.toBits (a.convert b (a.ofBits x.toNat))).toUInt64

inductive FloatOp where
  | add | sub | mul | div | eq | lt | gt | math (op : Cde.MathOp)

def FloatOp.tag : FloatOp → Nat
  | .add => 0 | .sub => 1 | .mul => 2 | .div => 3
  | .eq => 4 | .lt => 5 | .gt => 6
  | .math .atan => 7 | .math .atan2 => 8
  | .math .sin => 9 | .math .cos => 10 | .math .rem => 11
  | .math .exp => 12 | .math .log => 13

/-- Both floating-point widths use the same operation numbers at the ABI. -/
@[inline] def FloatOp.ofTag (tag : UInt64) : FloatOp :=
  match tag with
  | 0 => .add | 1 => .sub | 2 => .mul | 3 => .div
  | 4 => .eq | 5 => .lt
  | 7 => .math .atan | 8 => .math .atan2
  | 9 => .math .sin | 10 => .math .cos | 11 => .math .rem
  | 12 => .math .exp | 13 => .math .log
  | _ => .gt

@[export lean_gen_f32]
def f32 (op x y : UInt64) : UInt64 :=
  let a := Float32.ofBits x.toUInt32
  let b := Float32.ofBits y.toUInt32
  match FloatOp.ofTag op with
  | .add => (a + b).toBits.toUInt64
  | .sub => (a - b).toBits.toUInt64
  | .mul => (a * b).toBits.toUInt64
  | .div => (a / b).toBits.toUInt64
  | .eq => if a == b then 1 else 0
  | .lt => if a < b then 1 else 0
  | .gt => if a > b then 1 else 0
  | .math fn => (fn.eval32 a b).toBits.toUInt64

@[export lean_gen_f64]
def f64 (op x y : UInt64) : UInt64 :=
  let a := Float.ofBits x
  let b := Float.ofBits y
  match FloatOp.ofTag op with
  | .add => (a + b).toBits
  | .sub => (a - b).toBits
  | .mul => (a * b).toBits
  | .div => (a / b).toBits
  | .eq => if a == b then 1 else 0
  | .lt => if a < b then 1 else 0
  | .gt => if a > b then 1 else 0
  | .math fn => (fn.eval64 a b).toBits

end LeanGen.Runtime
