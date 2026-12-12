# lean-gen

[![CI](https://github.com/palladin/lean-gen/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/palladin/lean-gen/actions/workflows/ci.yml)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue)](lean-toolchain)
[![MIT License](https://img.shields.io/badge/License-MIT-green)](LICENSE)

Tagless-final low-level code generation in Lean, following
[Oleg Kiselyov's approach](https://okmij.org/ftp/meta-programming/tutorial/genc.html#tf).

You write a kernel once against an abstract interface. One interpretation
evaluates the kernel in Lean, where you can prove that it agrees with a
specification written as an ordinary Lean function. The other compiles the same
kernel to AArch64 using [Kraken](https://github.com/AeneasVerif/kraken).
Differential tests compare the native result with the specification on generated inputs.

![Sum of squares. The middle equals sign connects Lean evaluation and execution of the generated AArch64 instructions in Kraken.](docs/lean-gen-overview.png)

## From a kernel to machine instructions

[KrakenCde](LeanGen/KrakenCde.lean) builds Kraken programs directly.
Kraken supplies the instruction model, execution semantics, proof tactics and
assembly printer. You can [step through the instructions](LeanGen/Kraken/Execute.lean)
in Lean or assemble the same program for native execution.

The middle **=** is the [compiler correctness theorem](LeanGen/Kraken/KernelPreservation.lean).
For every `CdeTop.Kernel` that compiles successfully, executing the generated
AArch64 instructions in Kraken agrees with evaluating the kernel in Lean.

```lean
theorem compileKernel_correct (p : Kernel ps r)
    (compiled : KrakenCde.compileKernel name p = .ok fs) :
    Agrees (ps := ps) (k := r) name fs (Semantics.evalKernel p)
```

[Agreement](LeanGen/Kraken/Preservation/Kernel.lean) covers every valid call
in a well-formed Kraken image with the required runtime helpers linked.
On return, the decoded result matches Lean and the caller’s memory, stack
pointer and callee-saved registers are preserved. A failed bounds check
reaches `abort`. A divergent kernel can take arbitrarily many machine steps.

The [proof](LeanGen/Kraken/Preservation/Sound.lean) follows the construction
of the kernel. With a proof that the Lean interpretation meets a specification,
`compileKernel_spec` gives the same guarantee for the generated instructions.
For the [loop above](LeanGen/Examples/Strymonas/Benchmarks/Kraken.lean),
`sumOfSquares_machine_spec` gives the result for every input array with
an explicit 96-byte stack requirement.

Two more theorems extend this agreement to writable arrays and named procedures.

- [`compileMutArray_correct`](LeanGen/Kraken/MutArrayPreservation.lean) covers
  every successfully compiled `MutArrayKernel`. On return, the scalar result
  and every element of the borrowed array match Lean. The rest of the caller’s
  memory is preserved.
- [`compileModule_correct`](LeanGen/Kraken/ModulePreservation.lean) covers
  every declared procedure in a successfully compiled `KernelModule`.
  Calls to earlier definitions may be inlined or use a branch and return.
  Read-only arguments may share storage.

### Running with a fuel budget

Successful compilation checks procedure signatures and [code layout](LeanGen/Kraken/Layout.lean).
Labels are unique and the program fits in the 64-bit address space, including
the entries added by `Module.execute`. The [image theorems](LeanGen/Kraken/LayoutPreservation.lean)
apply Kraken’s semantics at the addresses the runner uses.

[`Module.execute_correct`](LeanGen/Kraken/Execution.lean) connects those semantics
to the Lean runner. The [three compiler theorems](LeanGen/Kraken/ExecutePreservation.lean)
cover every valid call with enough stack, including kernels that use casts and
floating-point operations. Each AArch64 instruction costs one unit of fuel.
At a numeric helper entry, one more unit computes the result and returns to
the caller.

Every terminating call has a minimum fuel budget. Smaller budgets give
`out of fuel`. With enough fuel, a successful call always returns the same
machine state and a failed bounds check always reports `aborted`. If the
kernel diverges, every finite budget gives `out of fuel`.

## Examples

| Guide | What it shows |
| --- | --- |
| [Sum of squares](docs/examples/sum-of-squares.md) | Follow the kernel through desugaring, the source proof, the emitted AArch64 loop, and a differential test. |
| [Named procedures](LeanGen/Examples/Procedures/Kernel.lean) | Define `square` once and call it from `square_plus_one` and the loop in `sum_of_squares`. [Source proofs](LeanGen/Examples/Procedures/Correctness.lean) · [Kraken proof](LeanGen/Examples/Procedures/Kraken.lean) · [Native tests](LeanGenTests/Procedures.lean) |
| [Strymonas v2 examples](docs/examples/strymonas.md) | Explore 11 microbenchmarks, from dot products to decoding, plus introductory kernels and signal-processing specs. |
| [Arrays and pointers](LeanGen/Examples/Memory/Kernel.lean) | Read a matrix with `a[i][j]` and update a caller-owned array with `xs[i] := x * x`. Each index carries its dimension’s bound. The examples also cover ragged rows, inline arrays, and pointer-to-pointer writes. [Lean proofs](LeanGen/Examples/Memory/Correctness.lean) · [Kraken proof](LeanGen/Examples/Memory/Kraken.lean) · [Native tests](LeanGenTests/Memory.lean) |

## Building and running

Lake fetches the pinned dependencies. Native tests require a 64-bit AArch64
host with a system assembler and linker. CI runs on Apple silicon.

```sh
lake build
lake exe lean-gen-demo  # writes build/example/kernel.s
lake test
```

The current backend supports up to eight argument words and a 32 KiB local
frame. Scalars travel as raw bits in integer registers. An array takes a length
and a pointer. The pinned Kraken model lacks floating-point instructions, so
floating-point arithmetic, comparisons and conversions call
[Lean runtime helpers](LeanGen/Kraken/Runtime.lean).
The [helper proofs](LeanGen/Kraken/RuntimeCorrectness.lean) compare decoded
values with Lean arithmetic. For `Module.execute`, Lean also proves that each
[helper call](LeanGen/Kraken/LayoutPreservation.lean) returns through X30
and preserves caller memory and saved registers. For native execution, the
proof still assumes the linked machine code meets the [call contract](LeanGen/Kraken/Call.lean).
Differential tests exercise the linked helpers against Lean specifications.

[MIT license](LICENSE) · [Upstream attribution](NOTICE)
