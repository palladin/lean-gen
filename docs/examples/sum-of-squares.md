# Sum of squares

For `[1, 2, 3]`, the sum of squares is `1 + 4 + 9 = 14`. This example specializes
the Strymonas kernel to `UInt64` for the input, product, and sum. A single input of
`65_536` gives `4_294_967_296`.
[Upstream benchmark](https://github.com/strymonas/strymonas-ocaml/blob/69e20137a88d7bd44c6ca14158e057efcd9c20e1/benchmarks/benchmark_abstract.ml#L88-L92)

## The Lean specification

The specification squares each list element and folds the results with addition.
[Benchmark specs](../../LeanGen/Examples/Strymonas/Benchmarks/Spec.lean)

```lean
import LeanGen
import LeanGen.Testing.CCall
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
supplies the operations used by the `cde` block. In `C.Stm Unit .u64`,
`Unit` is the initial local state and `.u64` is the result's object type.
Its Lean denotation is `UInt64`, and the C backend emits `uint64_t`.
[Object types](../../LeanGen/Cde/Ty.lean) · [Benchmark kernels](../../LeanGen/Examples/Strymonas/Benchmarks/Kernel.lean)

```lean
def Kernel.sumOfSquares (C : Cde) {n} (input : C.Exp Unit (.array n .u64)) :
    C.Stm Unit .u64 :=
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
def desugared (C : Cde) {n} (input : C.Exp Unit (.array n .u64)) :
    C.Stm Unit .u64 :=
  C.withLocal (C.lit (k := .u64) 0) fun sum =>
    C.seq
      (C.forArray (C.weaken input) fun x =>
        C.addAssign sum (C.mul x x))
      (C.ret (C.dref sum))

example (C : Cde) {n} (xs : C.Exp Unit (.array n .u64)) :
    Kernel.sumOfSquares C xs = desugared C xs := rfl
```

<details>
<summary>Expand the loop and assignment into primitive operations</summary>

```lean
def primitives (C : Cde) {n} (input : C.Exp Unit (.array n .u64)) :
    C.Stm Unit .u64 :=
  C.newRef (C.lit (k := .u64) 0) fun p =>
    C.seq
      (C.forFin n fun i =>
        C.letL (C.arrayGet' (C.weaken input) i) fun x =>
          C.store p (C.add (C.load p) (C.mul x x)))
      (C.ret (C.load p))

example (C : Cde) {n} (xs : C.Exp Unit (.array n .u64)) :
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
value computed by the spec. [Equivalence proof](../../LeanGen/Examples/Strymonas/Benchmarks/Correctness.lean)

```lean
def runLean (xs : List UInt64) : Except Fault UInt64 :=
  xs
    |>.toArray
    |> Semantics.array (t := .u64)
    |> Kernel.sumOfSquares Semantics.backend
    |> Semantics.execute

#eval runLean [1, 2, 3]  -- Except.ok 14

example (xs : List UInt64) : runLean xs = .ok (Spec.sumOfSquares xs) :=
  Examples.Strymonas.Benchmarks.sumOfSquares64_correct xs
```

For kernels with `while` loops, `Semantics.checkedBackend fuel` reports
`.error .timeout` when a loop exhausts its iteration budget. The unbounded
interpreter gives a nonterminating loop the mathematical denotation
`.error .diverged`. Executing such a loop runs forever.
[Semantic interpreter](../../LeanGen/Semantics.lean)

## Generating C

Passing `CCde.backend` to the same kernel selects the C interpretation.
[Code generator](../../LeanGen/CCde.lean)

```lean
def cKernel := Kernel.sumOfSquares CCde.backend (n := .param 0)
def generatedC := CCde.preamble ++ CCde.renderArray .u64 .u64 "sum_squares_u64" cKernel
```

```c
#include <stdint.h>
#include <stddef.h>

uint64_t sum_squares_u64(size_t n, const uint64_t *input) {
  uint64_t acc = 0;
  for (size_t i = 0; i < n; ++i) {
    const uintmax_t x = input[i];
    acc += x * x;
  }
  return acc;
}
```

The C loop loads each element into `uintmax_t` for unsigned multiplication.
Storing the sum in `uint64_t` keeps the low 64 bits, matching Lean's `UInt64`.
In index positions, `cde` accepts literals below `2^32`. For larger indices,
`C.index n fits` takes a proof of `n < USize.size`, and `C.index? n` returns
`none` on overflow. Generated C checks that the target's `size_t` can represent
each index literal.

## Testing the compiled kernel

Plausible generates and shrinks lists of Lean inputs. For each list,
`CCall.ArrayArgs.ofList 0` supplies the first compiled function with its input
array and length. `compiled.invokeMany` runs the executable on a batch.
Here the C result already has the spec's output type, so `Except.ok` passes the
`UInt64` through for comparison with `Spec.sumOfSquares`.
[C invocation](../../LeanGen/Testing/CCall.lean) · [Differential testing](../../LeanGen/Testing/Differential.lean)

```lean
def checkC (dir : System.FilePath) : IO Bool := do
  let compiled ← CCall.compileArray dir ⟨"O2", #["-O2"]⟩ .u64 .u64
    #[("sum_squares_u64", cKernel)]
  let test : Differential (List UInt64) UInt64 _ _ := {
    spec := Spec.sumOfSquares
    adapter := ⟨CCall.ArrayArgs.ofList 0, Except.ok⟩
    invokeMany := compiled.invokeMany }
  let report ← test.run {} #[[], [1, 2, 3], [65_536]]
  return report.failure.isNone

#eval checkC "build/example"  -- true
```

The suite also exercises input and output adaptation with a `List Nat → Nat`
spec. It tests generated C at `-O0`, at `-O2`, and with address and undefined
behavior sanitizers. With the pinned Lean toolchain and a C compiler installed,
run these commands from the repository root. [Test suite](../../LeanGenTests/Differential.lean)

```sh
lake build
lake exe lean-gen-demo  # writes build/example/kernel.c
lake test
lake test -- 42 160     # use seed 42 and 160 random samples per property
```

A failed C call or spec mismatch reports the executable and request paths. To
replay those inputs, run the executable with the request path as its only argument.
