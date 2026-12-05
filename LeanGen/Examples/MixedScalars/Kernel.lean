import LeanGen.Cde.Notation

set_option autoImplicit false

namespace LeanGen.Examples.MixedScalars.Kernel

open scoped LeanGen.Cde

def sumLevels (C : Cde) (samples : C.Arr .i16) (gains : C.Arr .f32) :
    C.Stm Unit .u64 :=
  cde {
    let mut total : .u64 := 0
    for i in [:C.indexMin (C.arrayLen samples) (C.arrayLen gains)] do
      let sample := C.cast .f32 samples[i]
      let level := C.cast .u8 (sample * gains[i])
      total += C.cast .u64 level
    return total
  }

end LeanGen.Examples.MixedScalars.Kernel
