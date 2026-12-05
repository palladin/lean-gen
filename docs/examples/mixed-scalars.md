# Mixed scalar types

This kernel scales signed 16-bit samples by per-sample `Float32` gains, converts
each product to an unsigned byte, and sums the byte levels in a `UInt64`.
For `[-10, 7, 300]` with gains `[1.0, 0.5, 1.0]`, the levels are
`[0, 3, 255]` and the sum is `258`.

## The Lean specification

The spec pairs samples and gains with `zipWith`, so it stops when either list
runs out. It uses ordinary Lean conversions for each pair. [Specification](../../LeanGen/Examples/MixedScalars/Spec.lean)

```lean
import LeanGen

open LeanGen LeanGen.Examples.MixedScalars
open scoped LeanGen.Cde

#eval Spec.sumLevels [-10, 7, 300] [1.0, 0.5, 1.0]  -- 258
```

## The kernel

Each array, local, and result has its own object type. The loop bound is the
shorter of the two array lengths. The casts mark where arithmetic changes
type. [Kernel](../../LeanGen/Examples/MixedScalars/Kernel.lean)

```lean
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
```

`Cde` supports signed and unsigned 8-, 16-, 32-, and 64-bit integers,
Lean `Float32` (C `float`), and Lean `Float` (C `double`). For multiplication,
Lean selects the `Cde.Num` operations that the backend supplies for the operands'
type. Fixed-width integer arithmetic wraps at its declared width.

Float-to-integer conversion truncates toward zero, clamps to the destination
range, and maps NaN to zero. Floating-point kernels target IEEE binary32 and
binary64 with round-to-nearest-even and `FLT_EVAL_METHOD == 0`. Each operation
rounds at its declared precision. [Scalar operations](../../LeanGen/Cde/Scalar.lean)

## Proof and compiled-C test

The proof relates evaluation of the kernel on two Lean arrays to the spec on the
two original lists, including lists of different lengths.
[Equivalence proof](../../LeanGen/Examples/MixedScalars/Correctness.lean)

```lean
example (samples : List Int16) (gains : List Float32) :
    Semantics.execute (sumLevels Semantics.backend (Semantics.array (t := .i16) samples.toArray)
      (Semantics.array (t := .f32) gains.toArray)) =
      .ok (Spec.sumLevels samples gains) :=
  sumLevels_correct samples gains
```

The differential test generates pairs of Lean lists, lowers them to two C arrays
with independent lengths, and compares the compiled function's `UInt64` result
with `Spec.sumLevels`. Fixed inputs also exercise empty arrays, unequal lengths,
infinities, and NaN. Run the test with `lake test`. [Compiled-C test](../../LeanGenTests/Scalars.lean)
