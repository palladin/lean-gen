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

![Sum of squares. The middle equals sign connects Lean evaluation and execution of the generated AArch64 instructions in Kraken.](docs/lean-gen-overview.png)

## From a kernel to machine instructions

The [semantic interpreter](LeanGen/Semantics.lean), [AArch64Cde](LeanGen/AArch64Cde.lean)
and [X64Cde](LeanGen/X64Cde.lean) interpret the same `Cde` and `CdeTop` operations.
The two compilers share [binding and storage rules](LeanGen/Kraken/Compiler.lean).
Each chooses its own instructions and calling convention. Kraken executes
and prints the resulting program for each target.

### Compiler correctness

The middle **=** in the diagram stands for `compileKernel_correct`.
For every successfully compiled kernel, executing the generated instructions
in Kraken agrees with evaluating the kernel in Lean. Each target has its own
proof against its own instruction semantics.

| Theorem | Scope | AArch64 | System V x86-64 |
| --- | --- | --- | --- |
| `compileKernel_correct` | Every `CdeTop.Kernel` | [Proof](LeanGen/Kraken/KernelPreservation.lean) | [Proof](LeanGenX64/KernelPreservation.lean) |
| `compileMutArray_correct` | Every `MutArrayKernel`, including the final buffer contents | [Proof](LeanGen/Kraken/MutArrayPreservation.lean) | [Proof](LeanGenX64/MutArrayPreservation.lean) |
| `compileModule_correct` | Every declared procedure in a `KernelModule` | [Proof](LeanGen/Kraken/ModulePreservation.lean) | [Proof](LeanGenX64/ModulePreservation.lean) |

For example, the x86-64 theorem relates the final Kraken program to the
direct evaluator.

```lean
theorem compileKernel_correct (p : Kernel ps r)
    (compiled : X64Cde.kernelProgram name p = .ok program) :
    Agrees (ps := ps) (r := r) name program (Semantics.evalKernel p)
```

Agreement covers every valid call with sufficient stack in a well-formed
Kraken image with the required runtime helpers linked. On return, the decoded
result matches Lean. The procedure restores the stack and callee-saved
registers and preserves caller memory outside any writable buffer.
A failed bounds check reaches `abort`. A divergent kernel can take
arbitrarily many machine steps.

A proof that the Lean evaluator meets a specification transfers to the
generated program via `compileKernel_spec`, `compileMutArray_spec` or
`compileModule_spec`. See the sum-of-squares loop on
[AArch64](LeanGen/Examples/Strymonas/Benchmarks/Kraken.lean) and
[x86-64](LeanGenX64/Examples.lean).

### Running generated code with a fuel budget

The [AArch64](LeanGen/Kraken/ExecutePreservation.lean) and
[x86-64](LeanGenX64/ExecutePreservation.lean) execution theorems cover
the same three cases for every fuel budget. Successful compilation checks
the code layout, including the runner’s entry points. Each instruction
costs one unit of fuel. At a numeric helper entry, one more unit computes
the result and returns to the caller.

Every terminating call has a minimum fuel budget. Smaller budgets give
`out of fuel`. With enough fuel, a successful call always returns the same
machine state and a failed bounds check always reports `aborted`. If the
kernel diverges, every finite budget gives `out of fuel`.

## Examples

| Guide | What it shows |
| --- | --- |
| [Sum of squares](docs/examples/sum-of-squares.md) | Follow the kernel through desugaring, the source proof, the emitted AArch64 loop, and a differential test. |
| [Named procedures](LeanGen/Examples/Procedures/Kernel.lean) | Define `square` once and call it from `square_plus_one` and the loop in `sum_of_squares`. [Source proofs](LeanGen/Examples/Procedures/Correctness.lean) · [AArch64 proof](LeanGen/Examples/Procedures/Kraken.lean) · [x86-64 proofs](LeanGenX64/Examples.lean) · [Native tests](LeanGenTests/Procedures.lean) |
| [Strymonas v2 examples](docs/examples/strymonas.md) | Explore 11 microbenchmarks, from dot products to decoding, plus introductory kernels and signal-processing specs. |
| [Arrays and pointers](LeanGen/Examples/Memory/Kernel.lean) | Read a matrix with `a[i][j]` and update a caller-owned array with `xs[i] := x * x`. Each index carries its dimension’s bound. The examples also cover ragged rows, inline arrays, and pointer-to-pointer writes. [Lean proofs](LeanGen/Examples/Memory/Correctness.lean) · [AArch64 proof](LeanGen/Examples/Memory/Kraken.lean) · [x86-64 proof](LeanGenX64/Examples.lean) · [Native tests](LeanGenTests/Memory.lean) |

### Regions and local records

A [region](LeanGen/Cde/Ty.lean) tracks the stack of live local cells.
`.empty` means the kernel has no locals. The evaluator starts with the
caller's memory, which defaults to `Unit`. A mutable binding extends the
stack to `.local t σ`. Its address can be used in that scope and nested
scopes, and Lean rejects attempts to return it to the enclosing scope.

With `open scoped LeanGen.Cde`, [`cde_struct`](LeanGen/Cde/Record.lean) declares
a `Cde.Ty` and typed field paths. For example, `p.x` reads from the place
`C.field p Point.xField`. Taking its address with `C.addr p.x` preserves aliasing.

```lean
cde_struct Point where
  x : .u32
  y : .u32

def pointNorm (C : Cde) (x y : C.Exp .empty .u32) : C.Stm .empty .u32 :=
  cde {
    let mut p : Point := { x := x, y := y }
    p.x := p.x + 1
    return p.x * p.x + p.y * p.y
  }
```

The [particle example](LeanGen/Examples/Memory/Kernel.lean) nests two points
and a float in one record. Both targets reserve eight bytes per leaf in
declaration order. Local arrays can contain records. Fields can hold by-value
cells or nested records. Whole-record assignment, inline array fields and
passing records by value are outside this fragment.
[Lean proof](LeanGen/Examples/Memory/Correctness.lean) · [AArch64 proof](LeanGen/Examples/Memory/Kraken.lean) · [x86-64 proof](LeanGenX64/Examples.lean) · [Tests](LeanGenTests/Records.lean)

## Building and running

Lake fetches the pinned dependencies. The demo and native tests select the
host architecture. CI builds the library, assembles the examples and runs
the test suite on Linux x86-64, Linux ARM64 and Apple silicon.

```sh
lake build
lake exe lean-gen-demo  # writes build/example/kernel.s
lake test
```

To inspect either target on the same host, select the instruction set and
an output directory. Both use the host’s object format.

```sh
lake exe lean-gen-demo --target aarch64 build/arm
lake exe lean-gen-demo --target x86_64 build/x64
```

In Lean, [`NativeTarget.render`](LeanGen/Kraken/Target.lean) accepts a module
compiled for that target. Kraken's models define overlapping names, so Lake
builds the x86-64 model and printer in a separate executable. The worker takes
[typed x86-64 operations](LeanGen/Kraken/X64/Plan.lean) and expands them into
the same [Kraken instructions](LeanGenX64/Lower.lean) for evaluation and printing.
Import `LeanGenX64` to work with the x86-64 AST and its proofs directly.

Each backend supports up to eight argument words and a 32 KiB local
frame. Scalars travel as raw bits. An array takes a length and a pointer.
AArch64 passes all eight words in registers. System V x86-64 passes the
first six in registers and the remaining two on the stack.

Both targets implement floating-point arithmetic, comparisons and conversions
through [Lean runtime helpers](LeanGen/Kraken/Runtime.lean).
The [helper proofs](LeanGen/Kraken/RuntimeCorrectness.lean) compare decoded
values with Lean arithmetic. Lean proves that the runners implement the
helper contracts, including the return through
[X30 on AArch64](LeanGen/Kraken/LayoutPreservation.lean) or
[the stack on x86-64](LeanGenX64/LayoutPreservation.lean).
The native tests exercise the printer, assembler and linked runtime
against Lean specifications. These steps lie outside the machine proofs.

[MIT license](LICENSE) · [Upstream attribution](NOTICE)
