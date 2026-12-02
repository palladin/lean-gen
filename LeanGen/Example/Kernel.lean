import LeanGen.Cde.Notation

set_option autoImplicit false

namespace LeanGen.Example

open scoped LeanGen.Cde

/-- Imperative sum of squares: local accumulator, array loop, and scalar update. -/
def kernel (B : Cde) (input : B.Arr UInt32) : B.Stm Unit UInt32 :=
  B.withAccumulator (B.u32 0) fun sum =>
    B.forArray input fun x =>
      sum += x * x

end LeanGen.Example
