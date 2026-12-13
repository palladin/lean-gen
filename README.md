# lean-gen

[![CI](https://github.com/palladin/lean-gen/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/palladin/lean-gen/actions/workflows/ci.yml)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue)](lean-toolchain)
[![MIT License](https://img.shields.io/badge/License-MIT-green)](LICENSE)

Tagless-final low-level code generation in Lean, following
[Oleg Kiselyov's approach](https://okmij.org/ftp/meta-programming/tutorial/genc.html#tf).

You write a kernel once against an abstract interface. One interpretation
evaluates it in Lean, where you can prove that it agrees with a specification
written as an ordinary Lean function. Two others compile the same kernel for
AArch64 and x86-64 using [Kraken](https://github.com/AeneasVerif/kraken).
Differential tests compare the native result with the specification on generated inputs.

![Three Lean proofs connect the sum-of-squares specification, the Lean evaluator, the generated Kraken program and the optimized AArch64 implementation. Native tests compare the optimized result with the specification.](docs/lean-gen-overview-aarch64.png)

[How to read the sum-of-squares diagram](LeanGenTests/Fixtures/SumOfSquares/Walkthrough.lean)

## Examples

| Collection | Where to start |
| --- | --- |
| [Strymonas benchmarks](LeanGen/Examples/Strymonas/Benchmarks) | [11 microbenchmarks](LeanGenTests/Strymonas.lean) with signed 32-bit terms and 64-bit accumulators. |
| [Run-length encoding](LeanGen/Examples/Strymonas/RunLengthEncoding) | Encode and decode Boolean runs or count consecutive equal values. |
| [Mandelbrot set](LeanGen/Examples/Mandelbrot) | [Spec](LeanGen/Examples/Mandelbrot/Spec.lean) · [Cde kernels](LeanGen/Examples/Mandelbrot/Kernel.lean) · [Theorems](LeanGen/Examples/Mandelbrot/Correctness.lean) · Run `lake exe mandelbrot` with `ffplay` installed. |
| [Software-defined radio](LeanGen/Examples/SDR) | [AM radio](LeanGen/Examples/SDR/AmRadio), [sliding windows](LeanGen/Examples/SDR/SlidingWindow), [StreamIt FM](LeanGen/Examples/SDR/StreamItFm) and [GNU Radio FM](LeanGen/Examples/SDR/GnuRadioFm). |
