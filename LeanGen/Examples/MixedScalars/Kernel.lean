import LeanGen.Cde.Notation

set_option autoImplicit false

namespace LeanGen.Examples.MixedScalars.Kernel

open scoped LeanGen.Cde

def sumLevels (C : Cde) {n m : Cde.Extent}
    (samples : C.Exp Unit (.array n .i16)) (gains : C.Exp Unit (.array m .f32)) :
    C.Stm Unit .u64 :=
  cde {
    let mut total : .u64 := 0
    for i in [:C.indexMin (C.extent n) (C.extent m)] do
      let sample := C.cast .f32 (C.getAtIndex samples i)
      let level := C.cast .u8 (sample * C.getAtIndex gains i)
      total += C.cast .u64 level
    return total
  }

end LeanGen.Examples.MixedScalars.Kernel
