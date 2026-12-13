import LeanGen.Cde.C32
import LeanGen.CdeTop
import LeanGen.Examples.Array

set_option autoImplicit false

namespace LeanGen.Examples.SDR.GnuRadioFm.Kernel

/-- The two input planes hold the in-phase and quadrature components. -/
def demodQuadFm (C : Cde) (gain : Float32)
    {σ : Cde.Region} {n m cap : Cde.Dim}
    (is : C.Exp σ (.array n .f32)) (qs : C.Exp σ (.array m .f32))
    (out : C.Local σ (.array cap .f32)) : C.Stm σ .u64 :=
  let len := C.indexMin (C.dim n) (C.dim m)
  let count := C.sizeOps.distance (C.indexMin (C.index 1) len) len
  writeArray C out count fun j =>
    let next := C.indexNext j len
    let previous := C.complex (C.getAtIndex is j) (C.getAtIndex qs j)
    let current := C.complex (C.getAtIndex is next) (C.getAtIndex qs next)
    C.mul (C.lit gain) (current.mulConj previous).arg

def demodQuadFmProc (C : CdeTop) (gain : Float32) :
    C.Proc [.array .f32, .array .f32] .u64 (some .f32) :=
  C.argArray .read "is" fun is => C.argArray .read "qs" fun qs =>
    C.argArray .write "out" fun out =>
      demodQuadFm C gain (C.weaken is) (C.weaken qs) out

end LeanGen.Examples.SDR.GnuRadioFm.Kernel
