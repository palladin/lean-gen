import LeanGen.Cde.Notation

set_option autoImplicit false

namespace LeanGen.Examples.MixedScalars.Kernel

open scoped LeanGen.Cde

def sumLevels (C : Cde) (samples : C.Arr Int16) (gains : C.Arr Float32) :
    C.Stm Unit UInt64 :=
  cde {
    let mut total : UInt64 := 0
    for i in [:C.indexMin (C.arrayLen samples) (C.arrayLen gains)] do
      let sample := C.cast Float32 samples[i]
      let level := C.cast UInt8 (sample * gains[i])
      total += C.cast UInt64 level
    return total
  }

end LeanGen.Examples.MixedScalars.Kernel
