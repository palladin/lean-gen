# lean-gen

[![CI](https://github.com/palladin/lean-gen/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/palladin/lean-gen/actions/workflows/ci.yml)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue)](lean-toolchain)
[![MIT License](https://img.shields.io/badge/License-MIT-green)](LICENSE)

Tagless-final low-level code generation in Lean, following
[Oleg Kiselyov's approach](https://okmij.org/ftp/meta-programming/tutorial/genc.html#tf).

You write a kernel once against an abstract interface. One interpretation
evaluates the kernel in Lean, where you can prove that it agrees with a
specification written as an ordinary Lean function. The other compiles the same
kernel for LLVM. Differential tests check that the compiled code and the
specification give the same result on generated inputs.

![The sum-of-squares kernel with its Lean interpretation, the emitted LLVM loop body, and the Lean specification.](docs/lean-gen-overview.png)

The kernel in the diagram sums the squares of `[1, 2, 3]` to get `14`.
Lean proves its source evaluation equals the specification for every input.
The compiler correctness theorem covers standalone kernels and every named
export of a `CdeTop.KernelModule`, including calls to earlier definitions.
When compilation and target emission succeed and the input buffers fit, IR
execution agrees with Lean evaluation on returns, bounds failures, and divergence.
A successful return also preserves the caller’s memory.
[Module theorem](LeanGen/LLVM/ModulePreservation.lean) ·
[Standalone theorem](LeanGen/LLVM/KernelPreservation.lean) ·
[Definition of agreement](LeanGen/LLVM/Correctness.lean)

Differential tests exercise the printer and native calling convention. They
compile the emitted `.ll` with Clang and compare results with the same Lean
specifications on Plausible-generated inputs.

## Examples

| Guide | What it shows |
| --- | --- |
| [Sum of squares](docs/examples/sum-of-squares.md) | Follow the kernel through desugaring, both proofs, the emitted LLVM loop, and a differential test. |
| [Named procedures](LeanGen/Examples/Procedures/Kernel.lean) | Define `square` once and call it from `square_plus_one` and the loop in `sum_of_squares`. [Source proofs](LeanGen/Examples/Procedures/Correctness.lean) · [Compiled IR proofs](LeanGen/Examples/Procedures/LLVM.lean) · [Native tests](LeanGenTests/Procedures.lean) |
| [Strymonas v2 examples](docs/examples/strymonas.md) | Explore 11 microbenchmarks, from dot products to decoding, plus introductory kernels and signal-processing specs. |
| [Arrays and pointers](LeanGen/Examples/Memory/Kernel.lean) | Read a matrix with `a[i][j]`, where each index has its dimension’s bound. The examples also cover ragged rows, inline arrays, and pointer-to-pointer writes. [Lean proofs](LeanGen/Examples/Memory/Correctness.lean) · [Native tests](LeanGenTests/Memory.lean) |

Run `lake exe lean-gen-demo` to write the example functions to `build/example/kernel.ll`.
Run `lake test` to check the compiled kernels against their specs.

[MIT license](LICENSE) · [Upstream attribution](NOTICE)
