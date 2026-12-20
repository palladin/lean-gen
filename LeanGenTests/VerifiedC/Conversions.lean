import LeanGen.Cde.Scalar

/-! The native test and the generated adapter enumerate the same source and destination types. -/

set_option autoImplicit false

namespace LeanGenTests.VerifiedC
open LeanGen.Cde

def conversions : Array (Scalar × Scalar) :=
  let types : Array Scalar := #[.u8, .u16, .u32, .u64, .i8, .i16, .i32, .i64, .f32, .f64]
  types.flatMap fun src => types.map fun dst => (src, dst)

#guard conversions.toList.eraseDups.length == 100

end LeanGenTests.VerifiedC
