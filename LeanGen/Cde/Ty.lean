import LeanGen.Cde.Scalar

set_option autoImplicit false

namespace LeanGen.Cde

/-- The result types of object expressions and statements. -/
inductive Ty where
  | scalar (kind : Scalar)
  | index
  | bool
  | unit
  deriving DecidableEq

namespace Ty

/-- Interpret an object type as a Lean type for evaluation and I/O. -/
abbrev denote : Ty → Type
  | .scalar k => k.denote
  | .index => Nat
  | .bool => Bool
  | .unit => Unit

@[match_pattern] abbrev u8 := scalar .u8
@[match_pattern] abbrev u16 := scalar .u16
@[match_pattern] abbrev u32 := scalar .u32
@[match_pattern] abbrev u64 := scalar .u64
@[match_pattern] abbrev i8 := scalar .i8
@[match_pattern] abbrev i16 := scalar .i16
@[match_pattern] abbrev i32 := scalar .i32
@[match_pattern] abbrev i64 := scalar .i64
@[match_pattern] abbrev f32 := scalar .f32
@[match_pattern] abbrev f64 := scalar .f64

end Ty

/-- Object types available for C value declarations and array elements. -/
inductive TBase : Ty → Type
  | scalar (kind : Scalar) : TBase (.scalar kind)
  | index : TBase .index
  | bool : TBase .bool

@[match_pattern] abbrev TBase.int (k : IntType) := scalar (.int k)
@[match_pattern] abbrev TBase.word := scalar .u32
@[match_pattern] abbrev TBase.byte := scalar .u8

end LeanGen.Cde
