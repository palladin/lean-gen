# Strymonas v2 examples

The port includes 11 selected microbenchmarks from Strymonas v2.1.1 and two
introductory kernels. Each has a Lean specification, a low-level tagless-final
kernel, a semantic equivalence proof, and a differential test against the compiled LLVM module.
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

The reductions in the Lean benchmark suite use modular `UInt32` arithmetic.
Sum of squares also has a worked `UInt64` specialization. The upstream benchmark
uses a signed 64-bit accumulator.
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

## Introductory kernels

- `ex2` sums the first ten squares whose residue modulo 17 exceeds 7. The result is `853`.
- `sameSt` traverses the same source with two cursors, pairs successive values with multiples of three, and sums the pairs to get `24`.

Both kernels compile to zero-argument LLVM functions. [Specs](../../LeanGen/Examples/Strymonas/Spec.lean) ·
[Kernels](../../LeanGen/Examples/Strymonas/Kernel.lean) ·
[Proofs](../../LeanGen/Examples/Strymonas/Correctness.lean)

## Further Lean specifications

These examples have executable Lean specs with fixed reference cases.
[Reference cases](../../LeanGenTests/Strymonas.lean)

| Example | What the spec computes |
| --- | --- |
| [Run-length encoding](../../LeanGen/Examples/Strymonas/RunLengthEncoding/Spec.lean) | Encode and decode Boolean runs and count adjacent equal values. |
| [Sliding windows](../../LeanGen/Examples/Strymonas/SlidingWindow/Spec.lean) | Compute moving averages over full windows. |
| [AM radio](../../LeanGen/Examples/Strymonas/AmRadio/Spec.lean) | Upsample, modulate, and demodulate finite signals. |
| [GNU Radio FM](../../LeanGen/Examples/Strymonas/GnuRadioFm/Spec.lean) | Demodulate complex samples using the phase change between successive samples. |
| [StreamIt FM](../../LeanGen/Examples/Strymonas/StreamItFm/Spec.lean) | Filter and decimate samples, mix stereo channels to mono, and demodulate FM. |
