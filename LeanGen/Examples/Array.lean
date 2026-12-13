import LeanGen.Cde.Notation

/-! Array transformations with disjoint read-only inputs and a bounded output.
The return value counts initialized output cells. -/

set_option autoImplicit false

namespace LeanGen.Examples

open Cde (Region Dim Scalar)

/-- Evaluate the output length once. Every store checks its index against the caller's capacity. -/
def writeArray (C : Cde) {σ : Region} {cap : Dim} {k : Scalar}
    (out : C.Local σ (.array cap (.scalar k))) (count : C.Exp σ .index)
    (value : C.Exp σ .index → C.Exp σ (.scalar k)) : C.Stm σ .u64 :=
  C.letL count fun len =>
    C.seq (C.for_ (C.index 0) len fun i =>
      C.arraySet out (C.checkFin cap i) (value i))
      (C.ret (C.sizeOps.toUInt64 len))

/-- Store one cell at a variable output position, then advance the position. -/
def emitCell (C : Cde) {σ : Region} {cap : Dim} {k : Scalar}
    (out : C.Local σ (.array cap (.scalar k))) (pos : C.Local σ .index)
    (value : C.Exp σ (.scalar k)) : C.Stm σ .unit :=
  C.seq (C.arraySet out (C.checkFin cap (C.dref pos)) value)
    (C.assign pos (C.indexNext (C.dref pos) (C.dim cap)))

/-- Keep the output cursor local and return the final number of cells. -/
def withOutput (C : Cde) {σ : Region} {cap : Dim} {k : Scalar}
    (out : C.Local σ (.array cap (.scalar k)))
    (body : C.Local (.local .index σ) (.array cap (.scalar k)) →
      C.Local (.local .index σ) .index → C.Stm (.local .index σ) .unit) : C.Stm σ .u64 :=
  C.withLocal (C.index 0) fun pos =>
    C.seq (body (C.weakenLocal out) pos) (C.ret (C.sizeOps.toUInt64 (C.dref pos)))

end LeanGen.Examples
