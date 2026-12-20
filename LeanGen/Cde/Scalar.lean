/-! Fixed-width object scalars. A witness describes one value in a program. -/

set_option autoImplicit false

namespace LeanGen.Cde

/-- Fixed-width integer types with modular arithmetic. -/
inductive IntType where
  | u8 | u16 | u32 | u64 | i8 | i16 | i32 | i64
  deriving DecidableEq

abbrev IntType.denote : IntType → Type
  | .u8 => UInt8
  | .u16 => UInt16
  | .u32 => UInt32
  | .u64 => UInt64
  | .i8 => Int8
  | .i16 => Int16
  | .i32 => Int32
  | .i64 => Int64

/-- Numeric object types. Lean's binary64 type is named `Float`. -/
inductive Scalar where
  | int (kind : IntType)
  | f32
  | f64
  deriving DecidableEq, BEq, ReflBEq

/-- The Lean values represented by this numeric object type. -/
abbrev Scalar.denote : Scalar → Type
  | .int k => k.denote
  | .f32 => Float32
  | .f64 => Float

namespace IntType

def width : IntType → Nat
  | .u8 | .i8 => 8
  | .u16 | .i16 => 16
  | .u32 | .i32 => 32
  | .u64 | .i64 => 64

def isSigned : IntType → Bool
  | .i8 | .i16 | .i32 | .i64 => true
  | _ => false

def toInt : (k : IntType) → k.denote → Int
  | .u8 | .u16 | .u32 | .u64 => fun x => x.toNat
  | .i8 | .i16 | .i32 | .i64 => fun x => x.toInt

def ofInt : (k : IntType) → Int → k.denote
  | .u8 => UInt8.ofInt
  | .u16 => UInt16.ofInt
  | .u32 => UInt32.ofInt
  | .u64 => UInt64.ofInt
  | .i8 => Int8.ofInt
  | .i16 => Int16.ofInt
  | .i32 => Int32.ofInt
  | .i64 => Int64.ofInt

/-- Sign-extend a signed source before taking its low bits at the destination width. -/
private def toWord64 : (k : IntType) → k.denote → UInt64
  | .u8 | .u16 | .u32 => fun x => x.toUInt64
  | .u64 => id
  | .i8 | .i16 | .i32 => fun x => x.toInt64.toUInt64
  | .i64 => Int64.toUInt64

private def ofWord64 : (k : IntType) → UInt64 → k.denote
  | .u8 => UInt64.toUInt8
  | .u16 => UInt64.toUInt16
  | .u32 => UInt64.toUInt32
  | .u64 => id
  | .i8 => fun x => x.toUInt8.toInt8
  | .i16 => fun x => x.toUInt16.toInt16
  | .i32 => fun x => x.toUInt32.toInt32
  | .i64 => UInt64.toInt64

private def toFloat : (k : IntType) → k.denote → Float
  | .u8 | .u16 | .u32 | .u64 | .i8 | .i16 | .i32 | .i64 => fun x => x.toFloat

private def toFloat32 : (k : IntType) → k.denote → Float32
  | .u8 | .u16 | .u32 | .u64 | .i8 | .i16 | .i32 | .i64 => fun x => x.toFloat32

private def ofFloat : (k : IntType) → Float → k.denote
  | .u8 => Float.toUInt8
  | .u16 => Float.toUInt16
  | .u32 => Float.toUInt32
  | .u64 => Float.toUInt64
  | .i8 => Float.toInt8
  | .i16 => Float.toInt16
  | .i32 => Float.toInt32
  | .i64 => Float.toInt64

private def ofFloat32 : (k : IntType) → Float32 → k.denote
  | .u8 => Float32.toUInt8
  | .u16 => Float32.toUInt16
  | .u32 => Float32.toUInt32
  | .u64 => Float32.toUInt64
  | .i8 => Float32.toInt8
  | .i16 => Float32.toInt16
  | .i32 => Float32.toInt32
  | .i64 => Float32.toInt64

end IntType

namespace Scalar

@[match_pattern] abbrev u8 := int .u8
@[match_pattern] abbrev u16 := int .u16
@[match_pattern] abbrev u32 := int .u32
@[match_pattern] abbrev u64 := int .u64
@[match_pattern] abbrev i8 := int .i8
@[match_pattern] abbrev i16 := int .i16
@[match_pattern] abbrev i32 := int .i32
@[match_pattern] abbrev i64 := int .i64

/-- Interpret a natural literal at the precision of its object scalar type. -/
abbrev ofNat (k : Scalar) (n : Nat) : k.denote :=
  match k with
  | .int .u8 | .int .u16 | .int .u32 | .int .u64
  | .int .i8 | .int .i16 | .int .i32 | .int .i64
  | .f32 | .f64 => OfNat.ofNat n

def intType? : Scalar → Option IntType
  | .int k => some k
  | .f32 | .f64 => none

def width : Scalar → Nat
  | .int k => k.width
  | .f32 => 32
  | .f64 => 64

/-- Exact object representation, including negative zero and NaN payloads. -/
def toBits : (k : Scalar) → k.denote → Nat
  | .int k => fun x => (k.toInt x % (2 ^ k.width : Nat)).toNat
  | .f32 | .f64 => fun x => x.toBits.toNat

theorem toBits_u64 (x : UInt64) : Scalar.u64.toBits x = x.toNat := by
  change ((x.toNat : Int) % (2 ^ 64 : Nat)).toNat = _
  rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast x.toNat_lt_size)]
  rfl

def ofBits : (k : Scalar) → Nat → k.denote
  | .int k => fun n => k.ofInt n
  | .f32 => fun n => Float32.ofBits n.toUInt32
  | .f64 => fun n => Float.ofBits n.toUInt64

/-- Integer casts keep the low bits. Float-to-integer casts truncate and saturate,
mapping NaN to zero. Conversion to a float rounds directly to the target precision. -/
def convert (src dst : Scalar) (x : src.denote) : dst.denote :=
  match src, dst with
  | .int a, .int b => b.ofWord64 (a.toWord64 x)
  | .f32, .int b => b.ofFloat32 x
  | .f64, .int b => b.ofFloat x
  | .int a, .f32 => a.toFloat32 x
  | .int a, .f64 => a.toFloat x
  | .f32, .f32 | .f64, .f64 => x
  | .f32, .f64 => x.toFloat
  | .f64, .f32 => x.toFloat32

end Scalar

/-- Only IEEE binary32 and binary64 admit the floating-point math operations. -/
class inductive IsFloat : Scalar → Prop where
  | f32 : IsFloat .f32
  | f64 : IsFloat .f64

attribute [instance] IsFloat.f32 IsFloat.f64

/-- The non-arithmetic functions supported by the floating-point runtime. -/
inductive MathOp where
  | sin | cos | atan | atan2 | rem | exp | log

/-- Truncating remainder, including the sign of a zero result. Scaling the binary
significands to integers avoids rounding or overflowing the quotient. A finite
binary32 remainder is exactly representable in binary32, so widening is safe. -/
def floatRem (x y : Float) : Float :=
  if !x.isFinite || y.isNaN || y == 0 then 0 / 0
  else if x.abs < y.abs then x
  else
    let (a, e) := x.abs.frExp
    let (b, f) := y.abs.frExp
    let dividend := (a.scaleB 53).toUInt64.toNat <<< (e - f).toNat
    let divisor := (b.scaleB 53).toUInt64.toNat
    let result := (dividend % divisor).toUInt64.toFloat.scaleB (f - 53)
    if x < 0 then -result else result

/-- Keep the binary32 implementation unboxed in the native runtime. -/
@[inline] def MathOp.eval32 (op : MathOp) (x y : Float32) : Float32 :=
  match op with
  | .sin => x.sin
  | .cos => x.cos
  | .exp => x.exp
  | .log => x.log
  | .atan => x.atan
  | .atan2 => x.atan2 y
  | .rem => (floatRem x.toFloat y.toFloat).toFloat32

/-- Keep the binary64 implementation unboxed in the native runtime. -/
@[inline] def MathOp.eval64 (op : MathOp) (x y : Float) : Float :=
  match op with
  | .sin => x.sin
  | .cos => x.cos
  | .exp => x.exp
  | .log => x.log
  | .atan => x.atan
  | .atan2 => x.atan2 y
  | .rem => floatRem x y

/-- The second operand is zero for unary calls. The arguments to atan2 are y, x. -/
def MathOp.eval (op : MathOp) (k : Scalar) [h : IsFloat k] : k.denote → k.denote → k.denote :=
  match k, h with
  | .f32, _ => op.eval32
  | .f64, _ => op.eval64

end LeanGen.Cde
