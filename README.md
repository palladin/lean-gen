# lean-gen

Tagless-final low-level code generation in Lean, following
[Oleg Kiselyov's approach](https://okmij.org/ftp/meta-programming/tutorial/genc.html#tf).
Lean is the metalanguage. The semantic interpreter evaluates a kernel in Lean,
and the current code generator emits C from the same kernel. The specification
is an ordinary Lean function.
This package currently implements a small backend fragment.

![The sum-of-squares kernel desugars to tagless-final combinators. Lean proves its semantic result equals the spec for every input. Differential tests check the compiled C function against the same spec.](docs/lean-gen-overview.png)

The Strymonas v2.1.1 sum-of-squares benchmark returns `1 + 4 + 9 = 14` for `[1, 2, 3]`.
[Upstream benchmark](https://github.com/strymonas/strymonas-ocaml/blob/69e20137a88d7bd44c6ca14158e057efcd9c20e1/benchmarks/benchmark_abstract.ml#L88-L92)

Here the input, product, and sum are all `UInt64`. For `[65_536]` the result is
`4_294_967_296`. The library also lets a single kernel mix scalar types.

<details>
<summary>Lean imports and notation</summary>

```lean
import LeanGen
import LeanGen.Testing.CCall
import LeanGen.Testing.Differential

open LeanGen LeanGen.Testing
open scoped LeanGen.Cde
```

</details>

The [Lean spec](LeanGen/Examples/Strymonas/Benchmarks/Spec.lean) operates on a list.

```lean
def Spec.sumOfSquares (xs : List UInt64) : UInt64 :=
  xs
    |>.map (fun x => x * x)
    |>.foldl (· + ·) 0

#eval Spec.sumOfSquares [1, 2, 3]  -- 14
```

The kernel takes a backend `(C : Cde)` and an array with element type `.u64`.
In `C.Stm Unit .u64`, `Unit` is the initial local state and `.u64` is the
result type. Its Lean denotation, `Cde.Ty.denote .u64`, is `UInt64`. The C
generator emits a function returning `uint64_t`.
[Object types](LeanGen/Cde/Ty.lean) · [Strymonas kernel](LeanGen/Examples/Strymonas/Benchmarks/Kernel.lean)

```lean
def Kernel.sumOfSquares (C : Cde) (input : C.Arr .u64) :
    C.Stm Unit .u64 :=
  cde {
    let mut sum : .u64 := 0
    for x in input do
      sum += x * x
    return sum
  }
```

The block desugars to calls on `C`. Lean checks this with `rfl` for every backend.

```lean
def desugared (C : Cde) (input : C.Arr .u64) :
    C.Stm Unit .u64 :=
  C.newRef (C.lit (k := .u64) 0) fun sum =>
    C.seq
      (C.forArray input fun x =>
        C.addAssign sum (C.mul x x))
      (C.ret (C.dref sum))

example (C : Cde) (xs : C.Arr .u64) :
    Kernel.sumOfSquares C xs = desugared C xs := rfl
```

<details>
<summary>Unfold forArray and addAssign to the primitive operations</summary>

```lean
def primitives (C : Cde) (input : C.Arr .u64) :
    C.Stm Unit .u64 :=
  C.newRef (C.lit (k := .u64) 0) fun sum =>
    C.seq
      (C.for_ (C.index 0) (C.arrayLen input) fun i =>
        C.letL (C.arrayGet' input i) fun x =>
          C.assign sum (C.add (C.dref sum) (C.mul x x)))
      (C.ret (C.dref sum))

example (C : Cde) (xs : C.Arr .u64) :
    desugared C xs = primitives C xs := rfl
```

</details>

In a block, `let x := e` captures the current value of `e`. A `let mut` local can
be read by name and updated with `:=` or `+=`, including inside nested scopes.
Use `for i in [lo:hi] do` and `xs[i]` for indexed loops with an exclusive upper
bound. Blocks also support `while`, `if`/`else`, calls to Lean kernel helpers,
and a final `return`. [Notation](LeanGen/Cde/Notation.lean)

Passing `CCde.backend` to the kernel selects the C interpretation.

```lean
def cKernel := Kernel.sumOfSquares CCde.backend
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

The semantic interpreter reads a Lean `Array UInt64`. The [proof](LeanGen/Examples/Strymonas/Benchmarks/Correctness.lean)
relates the kernel on `xs.toArray` to the spec on the original list.

```lean
example (xs : List UInt64) :
    (xs |>.toArray |> Kernel.sumOfSquares Semantics.backend
      |> Semantics.execute) = some (Spec.sumOfSquares xs) :=
  Examples.Strymonas.Benchmarks.sumOfSquares64_correct xs
```

The C loop loads each element into `uintmax_t` for unsigned multiplication. Storing
the sum in `uint64_t` keeps the low 64 bits, matching Lean's `UInt64`.
In an index position, `cde` accepts literals below
`2^32`. Use `C.index n fits` for a larger index with a proof of `n < USize.size`.
For a computed `Nat`, `C.index? n` returns
`none` on overflow. Generated C checks that the target's `size_t` can represent every index literal.

Plausible generates and shrinks Lean inputs. The differential test lowers the inputs to C
arguments, runs the compiled kernel, and compares each adapted result with `Spec.sumOfSquares`.

<details>
<summary>Compile and test this kernel from Lean</summary>

```lean
def checkC (dir : System.FilePath) : IO Bool := do
  let c ← CCall.compileArray dir ⟨"O2", #["-O2"]⟩ .u64 .u64 #[("sum_squares_u64", cKernel)]
  let test : Differential (List UInt64) UInt64 _ _ := {
    spec := Spec.sumOfSquares
    adapter := ⟨CCall.ArrayArgs.ofList 0, Except.ok⟩
    invokeMany := c.invokeMany }
  return (← test.run {} #[[1, 2, 3]]).failure.isNone
```

</details>

## Mixing scalar types

`Cde` supports signed and unsigned 8-, 16-, 32-, and 64-bit integers, Lean
`Float32` (C `float`), and Lean `Float` (C `double`). Each input, local, and
result has its own type. For `x * x`, Lean uses the `Cde.Num` record that `C`
provides for the type of `x`. Write `C.cast .u8 x` to convert that value to a byte.

This kernel scales signed samples by per-sample gains and sums the resulting byte
levels. With samples `[-10, 7, 300]` and gains `[1.0, 0.5, 1.0]`, it adds
`0 + 3 + 255` and returns `258`.
[Lean spec](LeanGen/Examples/MixedScalars/Spec.lean) ·
[Kernel](LeanGen/Examples/MixedScalars/Kernel.lean) ·
[Equivalence proof](LeanGen/Examples/MixedScalars/Correctness.lean)

```lean
def sumLevels (C : Cde) (samples : C.Arr .i16) (gains : C.Arr .f32) :
    C.Stm Unit .u64 :=
  cde {
    let mut total : .u64 := 0
    for i in [:C.indexMin (C.arrayLen samples) (C.arrayLen gains)] do
      let sample := C.cast .f32 samples[i]
      let level := C.cast .u8 (sample * gains[i])
      total += C.cast .u64 level
    return total
  }
```

Fixed-width integer arithmetic wraps at the declared width. Float-to-integer
conversion truncates toward zero, clamps to the destination range, and maps NaN
to zero. Floating-point kernels target IEEE binary32 and binary64 with the default
round-to-nearest-even mode and `FLT_EVAL_METHOD == 0`. Each arithmetic operation
rounds at its declared precision.

## Running the examples

The tests also exercise both adapters with a `List Nat → Nat` spec. Generated C
is checked at `-O0`, `-O2`, and with address/undefined-behavior sanitizers.
With the pinned Lean toolchain and a C compiler installed:

```sh
lake build
lake exe lean-gen-demo  # writes the example functions to build/example/kernel.c
lake test              # compiled-C/spec differential tests
lake test -- 42 160     # choose seed and random sample count
```

For a failed C call or spec mismatch, the test prints the executable and request
paths. Run that executable with the request path as its only argument to replay the inputs.

## Strymonas examples

All **11 selected microbenchmarks** have an ordinary Lean spec, a tagless-final kernel,
an equivalence proof, and a compiled-C differential test. The tests cover the paper’s input
patterns at reduced sizes, unequal array lengths, take limits inside a row, and byte `255`
in the two-input decoder. The two closed examples are `ex2` and `sameSt`.

The [catalogue](docs/strymonas-v2-examples.json) maps every row in the paper’s table to
its input profiles and records the two omitted workloads, `mapsMegamorphic` and
`filtersMegamorphic`. The original Lean benchmark suite uses modular `UInt32` reductions. The additional
sum-of-squares instance uses `UInt64`. The upstream C benchmarks use a signed 64-bit accumulator. [Strymonas benchmark suite](https://arxiv.org/pdf/2412.15768#page=41)

Licensed under the [MIT License](LICENSE). Upstream attribution and license text
are in [NOTICE](NOTICE).
