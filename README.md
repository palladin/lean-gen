# lean-gen

[![CI](https://github.com/palladin/lean-gen/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/palladin/lean-gen/actions/workflows/ci.yml)
[![Lean 4.38.0-rc1](https://img.shields.io/badge/Lean-4.38.0--rc1-blue)](lean-toolchain)
[![MIT License](https://img.shields.io/badge/License-MIT-green)](LICENSE)

Tagless-final low-level code generation in Lean, following
[Oleg Kiselyov's approach](https://okmij.org/ftp/meta-programming/tutorial/genc.html#tf).

You write a kernel once against an abstract interface. One interpretation
evaluates it in Lean, where you can prove that it agrees with a specification
written as an ordinary Lean function. The other builds a typed C syntax tree,
which [lean-verified-c-compiler](https://github.com/kim-em/lean-verified-c-compiler)
compiles to x86-64 assembly for Linux. A [Lean proof](LeanGen/VerifiedCCde/KernelCorrectness.lean)
connects the evaluator to the C semantics of the generated kernel.
Differential tests compare the native result with the specification on generated inputs.

![The sum-of-squares kernel is evaluated in Lean and compiled through a checked C syntax tree to x86-64 Linux. The Lean evaluation matches the specification. The Lean evaluation also agrees with the C semantics. Native tests compare the generated code with the specification.](docs/lean-gen-overview-verified-c.png)

[How to read the sum-of-squares diagram](LeanGenTests/Fixtures/SumOfSquares/Walkthrough.lean)

## Examples

| Collection | Where to start |
| --- | --- |
| [Strymonas benchmarks](LeanGen/Examples/Strymonas/Benchmarks) | [11 microbenchmarks](LeanGenTests/Strymonas.lean) with signed 32-bit terms and 64-bit accumulators. |
| [Run-length encoding](LeanGen/Examples/Strymonas/RunLengthEncoding) | Encode and decode Boolean runs or count consecutive equal values. |
| [Mandelbrot set](LeanGen/Examples/Mandelbrot) | [Effects](LeanGen/Examples/Mandelbrot/Effects.lean) · [Spec](LeanGen/Examples/Mandelbrot/Spec.lean) · [Cde kernels](LeanGen/Examples/Mandelbrot/Kernel.lean) · [Theorems](LeanGen/Examples/Mandelbrot/Correctness.lean) · Run `lake exe mandelbrot` on x86-64 Linux with SDL3 development files and `pkg-config`. |
| [Software-defined radio](LeanGen/Examples/SDR) | [AM radio](LeanGen/Examples/SDR/AmRadio), [sliding windows](LeanGen/Examples/SDR/SlidingWindow), [StreamIt FM](LeanGen/Examples/SDR/StreamItFm) and [GNU Radio FM](LeanGen/Examples/SDR/GnuRadioFm). |
