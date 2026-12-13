# Strymonas v2 examples

Each of the 11 selected microbenchmarks from Strymonas v2.1.1 has a Lean
specification, a low-level tagless-final kernel, a semantic equivalence proof
and a native differential test. The tests run on the host architecture,
either AArch64 or x86-64.
[Upstream release](https://github.com/strymonas/strymonas-ocaml/tree/69e20137a88d7bd44c6ca14158e057efcd9c20e1)

## Microbenchmarks

Dot product and Cartesian product illustrate two ways to combine arrays. On
`[1, 2]` and `[3, 4, 5]`, the dot product stops at the shorter input and
computes `1 × 3 + 2 × 4 = 11`. The Cartesian product sums all six pairwise
products and gives `36`.

```lean
import LeanGen.Examples.Strymonas.Benchmarks.Spec

open LeanGen.Examples.Strymonas.Benchmarks

#eval Spec.dotProduct [1, 2] [3, 4, 5]  -- 11
#eval Spec.cart [1, 2] [3, 4, 5]        -- 36
```

| Operation | Lean kernels |
| --- | --- |
| Array reductions | `sum`, `sumOfSquares`, `sumOfSquaresEven` |
| Pairwise and Cartesian products | `dotProduct`, `cart` |
| Zipping and flattening | `flatMapAfterZipWith`, `zipWithAfterFlatMap`, `flatMapTake`, `zipFlatFlat` |
| Zipping filtered inputs | `zipFilterFilter` |
| Decoding two byte arrays | `decoding` |

The 11 benchmarks follow upstream's
[`sum_int_long`](https://github.com/strymonas/strymonas-ocaml/blob/69e20137a88d7bd44c6ca14158e057efcd9c20e1/lib/stream_cooked_fn.ml#L169-L170).
They compute each term in `Int32` and sign-extend it before adding it to the
`Int64` total. For example, three squares of `40_000` sum to `4_800_000_000`.
The decoder reads byte values from 0 through 255 stored in `Int32` arrays.
Lean defines wrapping at each width, including cases where signed overflow
would be undefined in C. The separate sum-of-squares walkthrough uses `UInt64`
throughout.
[Lean specifications](../../LeanGen/Examples/Strymonas/Benchmarks/Spec.lean) ·
[Kernels and proofs](../../LeanGen/Examples/Strymonas/Benchmarks) ·
[Sum-of-squares walkthrough](sum-of-squares.md)

The native tests cover the paper's input patterns at reduced sizes, unequal
array lengths, take limits inside a row, and byte `255` in the two-input decoder.
The catalogue maps all 13 rows in the paper's table to their input profiles and
records the two omitted workloads, `mapsMegamorphic` and `filtersMegamorphic`.
[Differential tests](../../LeanGenTests/Differential.lean) ·
[Example catalogue](../strymonas-v2-examples.json) ·
[Benchmark table in the paper](https://arxiv.org/pdf/2412.15768#page=41)

## Run-length encoding

The [codec](../../LeanGen/Examples/Strymonas/RunLengthEncoding/Spec.lean)
encodes and decodes Boolean runs. The decoding benchmark takes two encoded
inputs and counts the set bits in their pointwise OR, stopping at the end
of the shorter decoded input. The [reference cases](../../LeanGenTests/Strymonas.lean)
also cover counting adjacent equal values.

The radio and sliding-window examples have their own
[SDR collection](../../README.md#software-defined-radio).
