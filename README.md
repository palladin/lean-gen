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

![The sum-of-squares kernel with its Lean interpretation, an equivalent LLVM loop body, and the Lean specification.](docs/lean-gen-overview.png)

The kernel in the diagram sums the squares of `[1, 2, 3]` to get `14`.
Lean proves its source evaluation equals the specification for every input.
The compiler correctness theorem covers standalone kernels and every named
export of a `CdeTop.KernelModule`, including calls to earlier definitions.
When compilation and target validation succeed and the input buffers fit, the
target-specialized Lean IR agrees with Lean evaluation on returns, bounds failures, and divergence.
A read-only call preserves the caller’s memory. For a standalone kernel with a
writable array, Lean also proves that the compiled IR produces the same final
array and preserves the caller’s other allocations.
[Module theorem](LeanGen/LLVM/ModulePreservation.lean) ·
[Standalone theorem](LeanGen/LLVM/KernelPreservation.lean) ·
[Writable-array theorem](LeanGen/LLVM/MutArrayPreservation.lean) ·
[Target-width preservation](LeanGen/LLVM/Eval.lean) ·
[Definition of agreement](LeanGen/LLVM/Correctness.lean)

Lean’s LLVM emitter translates the function bodies. A small LLVM adapter supplies
raw memory operations, scalar instructions, and the native calling convention.
Clang compiles the resulting bitcode. Differential tests compare its execution
with the same Lean specifications on Plausible-generated inputs.

## Examples

| Guide | What it shows |
| --- | --- |
| [Sum of squares](docs/examples/sum-of-squares.md) | Follow the kernel through desugaring, both proofs, the emitted LLVM loop, and a differential test. |
| [Named procedures](LeanGen/Examples/Procedures/Kernel.lean) | Define `square` once and call it from `square_plus_one` and the loop in `sum_of_squares`. [Source proofs](LeanGen/Examples/Procedures/Correctness.lean) · [Compiled IR proofs](LeanGen/Examples/Procedures/LLVM.lean) · [Native tests](LeanGenTests/Procedures.lean) |
| [Strymonas v2 examples](docs/examples/strymonas.md) | Explore 11 microbenchmarks, from dot products to decoding, plus introductory kernels and signal-processing specs. |
| [Arrays and pointers](LeanGen/Examples/Memory/Kernel.lean) | Read a matrix with `a[i][j]` and update a caller-owned array with `xs[i] := x * x`. Each index carries its dimension’s bound. The examples also cover ragged rows, inline arrays, and pointer-to-pointer writes. [Lean proofs](LeanGen/Examples/Memory/Correctness.lean) · [Compiled in-place proof](LeanGen/Examples/Memory/LLVM.lean) · [Native tests](LeanGenTests/Memory.lean) |

## Building and running

Lake builds the host project with the pinned release. Kernel emission uses the
same Lean release built with LLVM 19. With the LLVM 19 development package,
Clang, and CMake installed, set `LLVM_CONFIG` to the path of its `llvm-config`
and run this once to link the emission toolchain in Elan.

```sh
sh native/install-toolchain.sh "$HOME/.cache/lean-gen/llvm"
```

`lake build` builds the project and the native adapter. `lake exe lean-gen-demo`
writes `build/example/kernel.bc`. To inspect it, run
`llvm-dis build/example/kernel.bc -o -`. `lake test` checks the compiled kernels
against their specs. On x86-64 Linux with multilib, `LEAN_GEN_TEST_I386=1 lake test`
runs the suite as 32-bit executables. The i386 floating-point return convention
quiets signaling NaNs. The transport tests check the sign, payload, and quiet bit.

[MIT license](LICENSE) · [Upstream attribution](NOTICE)
