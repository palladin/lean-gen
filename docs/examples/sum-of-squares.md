# Sum of squares

For `[1, 2, 3]`, the sum of squares is `1 + 4 + 9 = 14`. This walkthrough specializes
the test kernel `sumOfSquares` to `UInt64` for the input, product, and sum. A single input of
`65_536` gives `4_294_967_296`. The [Strymonas benchmark](strymonas.md) uses
`Int32` products and an `Int64` sum.
[Upstream benchmark](https://github.com/strymonas/strymonas-ocaml/blob/69e20137a88d7bd44c6ca14158e057efcd9c20e1/benchmarks/benchmark_abstract.ml#L88-L92)

## Reading the diagram

Each **=** in the [diagram](../lean-gen-overview.png) represents a Lean proof.

- **Left** — The [kernel’s Lean evaluation](../../LeanGenTests/Fixtures/SumOfSquares/Correctness.lean)
  agrees with the [specification](../../LeanGenTests/Fixtures/SumOfSquares/Spec.lean).
- **Middle** — [`compileKernel_correct`](../../LeanGen/Kraken/KernelPreservation.lean)
  proves that the generated AArch64 program agrees with Lean evaluation on valid
  calls. This proof covers every successfully compiled `CdeTop.Kernel`.
- **Right** — The [optimization proof](../../LeanGenTests/Fixtures/SumOfSquares/Simulation.lean)
  shows that the handwritten AArch64 loop returns the same result as the generated
  program and preserves the caller’s memory.

The dotted arrow shows [native differential testing](../../LeanGenTests/Differential.lean#L186-L208).
The tests run both AArch64 implementations on the same inputs and compare each
result directly with the Lean specification.

## The Lean specification

The specification squares each list element and folds the results with addition.
[Lean specification](../../LeanGenTests/Fixtures/SumOfSquares/Spec.lean)

```lean
import LeanGen
import LeanGenTests.Fixtures.SumOfSquares.Correctness
import LeanGen.Testing.NativeCall
import LeanGen.Testing.Differential

open LeanGen LeanGen.Testing
open LeanGen.Semantics (Fault)
open scoped LeanGen.Cde
```

```lean
def Spec.sumOfSquares (xs : List UInt64) : UInt64 :=
  xs
    |>.map (fun x => x * x)
    |>.foldl (· + ·) 0

#eval Spec.sumOfSquares [1, 2, 3]  -- 14
```

## The tagless-final kernel

Lean infers that `n` has type `Cde.Dim` from `.array n .u64`. At a call,
Lean infers the value of `n` from the input array's type. The loop reads each
element with an index of type `.fin n`. The backend argument `(C : Cde)`
supplies the operations used by the `cde` block. In `C.Stm .empty .u64`,
`.empty` means there are no enclosing local cells. The result type `.u64`
denotes Lean `UInt64` and occupies one AArch64 word.
[Object types](../../LeanGen/Cde/Ty.lean) · [Kernel](../../LeanGenTests/Fixtures/SumOfSquares/Kernel.lean)

```lean
def Kernel.sumOfSquares (C : Cde) {n} (input : C.Exp .empty (.array n .u64)) :
    C.Stm .empty .u64 :=
  cde {
    let mut sum : .u64 := 0
    for x in input do
      sum += x * x
    return sum
  }
```

The block expands to calls on `C`. The two definitions are equal by `rfl` for
every backend.

```lean
def desugared (C : Cde) {n} (input : C.Exp .empty (.array n .u64)) :
    C.Stm .empty .u64 :=
  C.withLocal (C.lit (k := .u64) 0) fun sum =>
    C.seq
      (C.forArray (C.weaken input) fun x =>
        C.addAssign sum (C.mul x x))
      (C.ret (C.dref sum))

example (C : Cde) {n} (xs : C.Exp .empty (.array n .u64)) :
    Kernel.sumOfSquares C xs = desugared C xs := rfl
```

<details>
<summary>Expand the loop and assignment into primitive operations</summary>

```lean
def primitives (C : Cde) {n} (input : C.Exp .empty (.array n .u64)) :
    C.Stm .empty .u64 :=
  C.newRef (C.lit (k := .u64) 0) fun p =>
    C.seq
      (C.forFin n fun i =>
        C.letL (C.arrayGet' (C.weaken input) i) fun x =>
          C.store p (C.add (C.load p) (C.mul x x)))
      (C.ret (C.load p))

example (C : Cde) {n} (xs : C.Exp .empty (.array n .u64)) :
    desugared C xs = primitives C xs := rfl
```

</details>

A `let x := e` captures the current value of `e`. A `let mut` local can be read
by name and updated with `:=` or `+=`, including in nested scopes. For indexed
loops, `for i in [lo:hi] do` excludes the upper bound, and `xs[i]` reads an
element with a matching bounded index. Use `C.checkFin n i` to validate a raw index. Blocks also support `while`, `if`/`else`, calls to Lean helpers, and a
final `return`. [Kernel notation](../../LeanGen/Cde/Notation.lean)

## Proving equivalence in Lean

With `Semantics.backend`, the kernel reads a Lean `Array UInt64` and returns
`Except Fault UInt64`. An out-of-bounds read yields `.error .outOfBounds`.
The theorem proves that for every list `xs`, this kernel succeeds with the
value computed by the spec. [Equivalence proof](../../LeanGenTests/Fixtures/SumOfSquares/Correctness.lean)

```lean
def runLean (xs : List UInt64) : Except Fault UInt64 :=
  xs
    |>.toArray
    |> Semantics.array (t := .u64)
    |> Kernel.sumOfSquares Semantics.backend
    |> Semantics.execute

#eval runLean [1, 2, 3]  -- Except.ok 14

example (xs : List UInt64) : runLean xs = .ok (Spec.sumOfSquares xs) :=
  LeanGenTests.Fixtures.SumOfSquares.sumOfSquares64_correct xs
```

For kernels with `while` loops, `Semantics.checkedBackend fuel` reports
`.error .timeout` when a loop exhausts its iteration budget. The unbounded
interpreter gives a nonterminating loop the mathematical denotation
`.error .diverged`. Executing such a loop runs forever.
[Semantic interpreter](../../LeanGen/Semantics.lean)

## Compiling and executing with Kraken

The [procedure](../../LeanGenTests/Fixtures/SumOfSquares/Kernel.lean) binds one read-only
array and passes it to `sumOfSquares`. The kernel initializes its own accumulator.
[`AArch64Cde.compileKernel`](../../LeanGen/AArch64Cde.lean) builds a module.
In the diagram, `AArch64.Module.program` extracts the
[reference Kraken program](../../LeanGenTests/Fixtures/SumOfSquares/Reference.lean) from it.
The [model runner](../../LeanGen/Kraken/Execute.lean) steps those instructions with a
bounded execution budget. For this example, `x0` holds the length and `x1` points
to the first array element. The result comes back in `x0`.

```lean
def Kernel.sumOfSquaresProc : CdeTop.Kernel [.array .u64] .u64 := .of fun C =>
  C.argArray .read "xs" fun xs => C.procBody (Kernel.sumOfSquares C xs)

def compiledSquares := AArch64Cde.compileKernel "sum_squares_u64" Kernel.sumOfSquaresProc

#eval show Except String UInt64 from do
  let fs ← compiledSquares
  let data := ([1, 2, 3] : List UInt64).flatMap UInt64.toBytes
  let start := AArch64.machine { X0 := 3, X1 := 0x100 } (data.At 0x100)
  let final ← fs.execute "sum_squares_u64" start 300
  return final.regs.X0  -- 14
```

Kraken prints the following function on macOS. The stack holds the length at
offset 0, the array address at 8, the running sum at 16 and the index at 24.
The unsigned comparison branches to the exit when the index reaches the length.
Shifting the index left by three multiplies it by the eight-byte element size.
`madd` multiplies the element by itself and adds the zero register. The next
`add` combines the product and the saved sum. The loop increments the index and
jumps back to the comparison.

```asm
_sum_squares_u64:
stp x29, x30, [sp, #-16]!
add x29, sp, #0
sub sp, sp, #80
str x0, [sp]
str x1, [sp, #8]
movz x9, #0, lsl #0
str x9, [sp, #16]
movz x9, #0, lsl #0
str x9, [sp, #24]
.L_sum_squares_u64_0:
ldr x9, [sp, #24]
ldr x10, [sp]
subs xzr, x9, x10
b.cs .L_sum_squares_u64_1
ldr x9, [sp, #8]
ldr x10, [sp, #24]
add x9, x9, x10, lsl #3
str x9, [sp, #32]
ldr x10, [sp, #32]
ldr x9, [x10]
str x9, [sp, #40]
ldr x9, [sp, #16]
str x9, [sp, #48]
ldr x9, [sp, #40]
ldr x10, [sp, #40]
madd x9, x9, x10, xzr
str x9, [sp, #56]
ldr x9, [sp, #48]
ldr x10, [sp, #56]
add x9, x9, x10
str x9, [sp, #64]
ldr x9, [sp, #64]
str x9, [sp, #16]
ldr x9, [sp, #24]
add x9, x9, #1
str x9, [sp, #24]
b .L_sum_squares_u64_0
.L_sum_squares_u64_1:
ldr x9, [sp, #16]
str x9, [sp, #72]
ldr x0, [sp, #72]
add sp, x29, #0
ldp x29, x30, [sp], #16
ret
```

The [general compiler theorem](../../LeanGen/Kraken/KernelPreservation.lean)
applies to this kernel. The [proof for this loop](../../LeanGenTests/Fixtures/SumOfSquares/Kraken.lean)
also establishes successful compilation and the exact stack requirement
using Kraken’s unbounded execution semantics.

```lean
theorem sumOfSquares_kernel_correct :
    ArrayKernelCorrect Kernel.sumOfSquaresProc "sum_squares_u64" 96
```

[ArrayKernelCorrect](../../LeanGen/Kraken/Correctness.lean) ties the instructions
to the result of `compileKernel`. The caller provides a 16-byte aligned stack
pointer, 96 bytes of stack space and a disjoint input array. The proof allows
any initial contents of that stack space and any well-formed Kraken layout.

At the loop header, the accumulator holds the sum for the prefix already
processed. The comparison either exits or permits a load from the next index.
Each iteration squares one element, adds it with `UInt64` wraparound and
advances the index. Induction on the remaining length proves termination.
On return, `x0` holds the same result as `Semantics.evalKernel`. The input,
other caller memory, stack pointer and callee-saved registers are preserved.
The corollary `sumOfSquares_machine_spec` connects this return value directly
to `Spec.sumOfSquares`.

The [model checks](../../LeanGenTests/Kraken.lean) also exercise concrete inputs.
Assembly printing and native execution are tested separately.

## Verifying a handwritten AArch64 implementation

The [handwritten Kraken program](../../LeanGenTests/Fixtures/SumOfSquares/Optimized.lean)
has a separate entry point. Its four-instruction loop loads one word, advances
the pointer by eight bytes, accumulates the square and tests the remaining count.
Kraken prints the following instructions.

```asm
_sum_squares_fast:
movz x2, #0, lsl #0
cbz x0, .L_fast_done
.L_fast_loop:
ldr x3, [x1], #8
madd x2, x3, x3, x2
subs x0, x0, #1
b.ne .L_fast_loop
.L_fast_done:
orr x0, xzr, x2
ret
```

The [simulation](../../LeanGenTests/Fixtures/SumOfSquares/Simulation.lean)
pairs the two loops at the same element index. Here `[sp, #k]` denotes a
word in the reference program’s stack frame. Each program can receive a
different copy of the input.

| Reference at the loop head | Handwritten program |
| --- | --- |
| Length minus index, `[sp] - [sp, #24]` | `x0` holds the remaining count |
| Element at index `[sp, #24]` | `x1` points to that element when the index is in bounds |
| Running sum, `[sp, #16]` | `x2` holds the same word |

An empty array branches directly to the return path. On a nonempty array
the two loads read the same value. The reference multiplies and adds
separately, while `madd` updates `x2` in one instruction. Both computations
wrap modulo `2^64`. At the exit, both procedures return the same word in
`x0` and preserve the caller’s memory and callee-saved registers.

```lean
theorem sumOfSquares_optimization_correct :
    ArrayRefinement KrakenProof.program Optimized.program 96 0
```

The [refinement relation](../../LeanGen/Kraken/Refinement.lean) compares
two machine programs. The numbers 96 and 0 are their respective stack
requirements in bytes. The [composition proof](../../LeanGenTests/Fixtures/SumOfSquares/Kraken.lean)
uses the compiler theorem and `sumOfSquaresProc_correct` to transfer the
specification to the optimized runner. The two runners can need different
amounts of fuel.

## Testing the compiled kernel

Plausible generates and shrinks lists of Lean inputs. The adapter converts each
list to an array. The native runner passes its length and data pointer to the
same `sumOfSquaresProc` used in the model check. `compiled.invokeMany` runs a batch.
Here the native result already has the spec's output type, so `Except.ok` passes the
`UInt64` through for comparison with `Spec.sumOfSquares`.
[Native invocation](../../LeanGen/Testing/NativeCall.lean) · [Differential testing](../../LeanGen/Testing/Differential.lean)

```lean
def checkNative (dir : System.FilePath) : IO Bool := do
  let runner ← NativeCall.runner
  let compiled ← NativeCall.compileProc dir runner "sum_squares_u64"
    (Kernel.sumOfSquaresProc runner.compiler.top)
  let test : Differential (List UInt64) UInt64 _ _ := {
    spec := Spec.sumOfSquares
    adapter := ⟨List.toArray, Except.ok⟩
    invokeMany := compiled.invokeMany }
  let report ← test.run {} #[[], [1, 2, 3], [65_536]]
  return report.failure.isNone

#eval checkNative "build/example"  -- true
```

On AArch64, the suite also assembles the reference and handwritten procedures
together and runs both on the same boundary cases and Plausible inputs.
A separate test exercises input and output adaptation with a `List Nat → Nat`
spec. On an AArch64 or x86-64 host, run the following from the repository root. [Test suite](../../LeanGenTests/Differential.lean)

```sh
lake build
lake test
lake test -- 42 160     # use seed 42 and 160 random samples per property
```

A failed native call or spec mismatch reports the executable and request paths. To
replay those inputs, run the executable with the request path as its only argument.
