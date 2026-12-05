import LeanGen.Cde.Notation

set_option autoImplicit false

namespace LeanGen.Examples.MixedScalars.Kernel

open scoped LeanGen.Cde

def sumLevels (B : Cde) [CdeEx B] (samples : B.Arr Int16) (gains : B.Arr Float32) :
    B.Stm Unit UInt64 :=
  cde {
    let mut total : UInt64 := 0
    for i in [:B.indexMin (B.arrayLen samples) (B.arrayLen gains)] do
      let sample := CdeEx.cast B Float32 samples[i]
      let level := CdeEx.cast B UInt8 (sample * gains[i])
      total += CdeEx.cast B UInt64 level
    return total
  }

end LeanGen.Examples.MixedScalars.Kernel
