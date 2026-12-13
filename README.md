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

![Sum of squares. Three proofs connect the Lean specification, Lean evaluation, reference Kraken AST and optimized AArch64 kernel. AArch64Cde.compileKernel builds the module and AArch64.Module.program extracts the reference AST. A dotted arrow shows native differential testing against the specification.](docs/lean-gen-overview.png)

## From a kernel to machine instructions

The [semantic interpreter](LeanGen/Semantics.lean), [AArch64Cde](LeanGen/AArch64Cde.lean)
and [X64Cde](LeanGen/X64Cde.lean) interpret the same `Cde` and `CdeTop` operations.
The two compilers share [binding and storage rules](LeanGen/Kraken/Compiler.lean).
Each chooses its own instructions and calling convention. Kraken executes
and prints the resulting program for each target.

### Compiler correctness

The three **=** signs in the diagram represent separate proofs.

- **Left** — The [algorithm proof](LeanGenTests/Fixtures/SumOfSquares/Correctness.lean)
  relates the kernel’s Lean evaluation to the ordinary
  [sum-of-squares specification](LeanGenTests/Fixtures/SumOfSquares/Spec.lean).
- **Middle** — `compileKernel_correct` relates Lean evaluation to execution of the
  generated Kraken program. Each backend has one proof covering all successfully
  compiled `CdeTop.Kernel` programs.
- **Right** — The [optimization proof](LeanGenTests/Fixtures/SumOfSquares/Simulation.lean)
  relates a [handwritten AArch64 loop](LeanGenTests/Fixtures/SumOfSquares/Optimized.lean)
  directly to the [generated reference](LeanGenTests/Fixtures/SumOfSquares/Reference.lean).

The dotted arrow shows [native differential testing](LeanGenTests/Differential.lean#L186-L208).
On AArch64, the tests run the optimized kernel and the reference kernel on the same
boundary cases and Plausible-generated inputs. Each result is compared directly
with the Lean specification.

The handwritten loop keeps the sum in `x2` and uses four instructions per element.
The [composed theorem](LeanGenTests/Fixtures/SumOfSquares/Kraken.lean) transfers the
Lean result to this implementation. The compiler continues to emit the reference
program.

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
`compileModule_spec`. The kernel in the [sum-of-squares walkthrough](docs/examples/sum-of-squares.md)
has proofs for [AArch64](LeanGenTests/Fixtures/SumOfSquares/Kraken.lean)
and [x86-64](LeanGenTests/X64.lean).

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

| Collection | Where to start |
| --- | --- |
| [Strymonas benchmarks](LeanGen/Examples/Strymonas/Benchmarks) | The [guide](docs/examples/strymonas.md) covers 11 microbenchmarks with signed 32-bit terms and 64-bit accumulators. |
| [Run-length encoding](LeanGen/Examples/Strymonas/RunLengthEncoding) | Encode and decode Boolean runs or count adjacent equal values with `apples`. |
| [SDR](LeanGen/Examples/SDR) | Explore [AM radio](LeanGen/Examples/SDR/AmRadio), [sliding windows](LeanGen/Examples/SDR/SlidingWindow), [StreamIt FM](LeanGen/Examples/SDR/StreamItFm) and [GNU Radio FM](LeanGen/Examples/SDR/GnuRadioFm). |

Each example has an ordinary Lean function in `Spec.lean`, a Cde implementation
in `Kernel.lean` and a proof in `Correctness.lean` that its Lean evaluation
agrees with the specification.

The codec and SDR kernels write to a caller-supplied array and return the number
of cells written. Given enough space, the [Lean proofs](LeanGen/Examples/ArrayCorrectness.lean)
cover every returned cell and show that the unused suffix is unchanged.
The [native tests](LeanGenTests/Outputs.lean) check both properties against the
specs. The machine theorems above cover single-buffer mutation. Procedures
combining read-only inputs with a writable array still need a machine proof.

### Software-defined radio

The [SDR collection](LeanGen/Examples/SDR.lean) follows Kobayashi and Kiselyov’s
[Complete Stream Fusion for Software-Defined Radio](https://okmij.org/ftp/meta-programming/SDR.pdf).
The kernels process finite samples. Sliding windows sum signed 32-bit samples
in 64 bits before converting to double precision. The FM demodulators use
Lean’s `Float32.atan` and `Float32.atan2` through typed runtime calls.

In this [AM example](LeanGenTests/SDR.lean),
each message sample spans two carrier samples. The demodulator keeps the positive
peak at the end of each pair.

```lean
import LeanGen.Examples.SDR

open LeanGen.Examples.SDR.AmRadio.Spec

#eval amModulate 2 0.5 [0, 1] [-1, 1, -1, 1] |> demodulate 2  -- [1.0, 1.5]
```

## Array arguments

Cde has one array type, `.array n t`. A read-only argument gives you a
`C.Exp σ (.array n t)`. A writable argument gives you a `C.Local σ (.array n t)`,
the same kind of place as a local array. The [decoder](LeanGen/Examples/Strymonas/RunLengthEncoding/Kernel.lean)
uses both.

```lean
def decodeProc (C : CdeTop) : C.Proc [.array .u8] .u64 (some .u8) :=
  C.argArray .read "bytes" fun bytes =>
    C.argArray .write "out" fun out =>
      decode C (C.weaken bytes) out
```

The signature lists the inputs, the scalar result and the element type of the
optional final writable array. `C.weaken` brings the input into the buffer's
scope. Writing `out[i] := x` uses `arraySet`, defined with `elementAddr` and
`store`. Only procedures without a writable argument can be called in expressions.

## Regions and local records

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

The [particle test](LeanGenTests/Fixtures/Memory/Kernel.lean) nests two points
and a float in one record. Both targets reserve eight bytes per leaf in
declaration order. Local arrays can contain records. Fields can hold by-value
cells or nested records. Whole-record assignment, inline array fields and
passing records by value are outside this fragment.
[Lean proof](LeanGenTests/Fixtures/Memory/Correctness.lean) · [AArch64 proof](LeanGenTests/Fixtures/Memory/Kraken.lean) · [x86-64 proof](LeanGenTests/X64.lean) · [Tests](LeanGenTests/Records.lean)

## Building and running

Lake fetches the pinned dependencies. The demo emits the 11 Strymonas benchmarks
for the host architecture. CI builds the library, assembles the examples and runs
the test suite on Linux x86-64, Linux ARM64 and Apple silicon.

```sh
lake build
lake exe lean-gen-demo  # writes build/example/kernel.s
lake test
```

Select a collection with `--examples`. Each command writes `kernel.s` in the
specified directory. Both targets use the host’s object format.

```sh
lake exe lean-gen-demo --examples rle build/rle
lake exe lean-gen-demo --examples sdr build/sdr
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

The [test fixtures](LeanGenTests/Fixtures) cover [scalar reductions](LeanGenTests/Fixtures/SumOfSquares),
[mixed scalars](docs/examples/mixed-scalars.md), [memory](LeanGenTests/Fixtures/Memory)
and [named procedures](LeanGenTests/Fixtures/Procedures).

[MIT license](LICENSE) · [Upstream attribution](NOTICE)
