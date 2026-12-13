import LeanGen.Cde.Scalar

/-! Both targets use the same Lean runtime for floating-point arithmetic and casts.
These external functions take and return raw bits in integer argument registers. -/

set_option autoImplicit false

namespace LeanGen.Runtime

def scalarTag : Cde.Scalar → Nat
  | .u8 => 0 | .u16 => 1 | .u32 => 2 | .u64 => 3
  | .i8 => 4 | .i16 => 5 | .i32 => 6 | .i64 => 7
  | .f32 => 8 | .f64 => 9

private def scalar (tag : UInt64) : Cde.Scalar :=
  match tag.toNat with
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

@[export lean_gen_f32]
def f32 (op x y : UInt64) : UInt64 :=
  let a := Float32.ofBits x.toUInt32
  let b := Float32.ofBits y.toUInt32
  match op.toNat with
  | 0 => (a + b).toBits.toUInt64
  | 1 => (a - b).toBits.toUInt64
  | 2 => (a * b).toBits.toUInt64
  | 3 => (a / b).toBits.toUInt64
  | 7 => a.atan.toBits.toUInt64
  | 8 => (a.atan2 b).toBits.toUInt64
  | 9 => a.sin.toBits.toUInt64
  | 10 => a.cos.toBits.toUInt64
  | 12 => a.exp.toBits.toUInt64
  | 13 => a.log.toBits.toUInt64
  | 11 => (Cde.floatRem a.toFloat b.toFloat).toFloat32.toBits.toUInt64
  | 4 => if a == b then 1 else 0
  | 5 => if a < b then 1 else 0
  | _ => if a > b then 1 else 0

@[export lean_gen_f64]
def f64 (op x y : UInt64) : UInt64 :=
  let a := Float.ofBits x
  let b := Float.ofBits y
  match op.toNat with
  | 0 => (a + b).toBits
  | 1 => (a - b).toBits
  | 2 => (a * b).toBits
  | 3 => (a / b).toBits
  | 7 => a.atan.toBits
  | 8 => (a.atan2 b).toBits
  | 9 => a.sin.toBits
  | 10 => a.cos.toBits
  | 12 => a.exp.toBits
  | 13 => a.log.toBits
  | 11 => (Cde.floatRem a b).toBits
  | 4 => if a == b then 1 else 0
  | 5 => if a < b then 1 else 0
  | _ => if a > b then 1 else 0

end LeanGen.Runtime
