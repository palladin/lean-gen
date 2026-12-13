import LeanGen.Cde.Notation

set_option autoImplicit false

namespace LeanGenTests.Fixtures.MixedScalars.Kernel
open LeanGen

open scoped LeanGen.Cde

def sumLevels (C : Cde) {n m}
    (samples : C.Exp .empty (.array n .i16)) (gains : C.Exp .empty (.array m .f32)) :
    C.Stm .empty .u64 :=
  cde {
    let mut total : .u64 := 0
    for i in [:C.indexMin (C.dim n) (C.dim m)] do
      let sample := C.cast .f32 (C.getAtIndex samples i)
      let level := C.cast .u8 (sample * C.getAtIndex gains i)
      total += C.cast .u64 level
    return total
  }

end LeanGenTests.Fixtures.MixedScalars.Kernel
