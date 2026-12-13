import LeanGen.CdeTop
import LeanGen.Examples.Array
import LeanGen.Examples.SDR.Math

set_option autoImplicit false

namespace LeanGen.Examples.SDR.GnuRadioFm.Kernel

/-- The two input planes hold the in-phase and quadrature components. -/
def demodQuadFm (C : Cde) (math : F32Math C) (gain : Float32)
    {σ : Cde.Region} {n m cap : Cde.Dim}
    (is : C.Exp σ (.array n .f32)) (qs : C.Exp σ (.array m .f32))
    (out : C.Local σ (.array cap .f32)) : C.Stm σ .u64 :=
  let len := C.indexMin (C.dim n) (C.dim m)
  let count := C.sizeOps.distance (C.indexMin (C.index 1) len) len
  writeArray C out count fun j =>
    let next := C.indexNext j len
    let pi := C.getAtIndex is j
    let pq := C.getAtIndex qs j
    let i := C.getAtIndex is next
    let q := C.getAtIndex qs next
    let real := C.add (C.mul i pi) (C.mul q pq)
    let imag := C.sub (C.mul q pi) (C.mul i pq)
    C.mul (C.lit gain) (math.atan2 imag real)

def demodQuadFmProc (C : CdeTop) (math : F32Math C.toCde) (gain : Float32) :
    C.Proc [.array .f32, .array .f32] .u64 (some .f32) :=
  C.argArray .read "is" fun is => C.argArray .read "qs" fun qs =>
    C.argArray .write "out" fun out =>
      demodQuadFm C math gain (C.weaken is) (C.weaken qs) out

end LeanGen.Examples.SDR.GnuRadioFm.Kernel
