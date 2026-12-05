# lean-gen

Tagless-final low-level code generation in Lean, following
[Oleg Kiselyov's approach](https://okmij.org/ftp/meta-programming/tutorial/genc.html#tf).
Lean is the metalanguage. The semantic interpreter evaluates a kernel in Lean,
and the current code generator emits C from the same kernel. The specification
is an ordinary Lean function.
This package currently implements a small backend fragment.

The Strymonas v2.1.1 sum-of-squares benchmark returns `1 + 4 + 9 = 14` for `[1, 2, 3]`.
[Upstream benchmark](https://github.com/strymonas/strymonas-ocaml/blob/69e20137a88d7bd44c6ca14158e057efcd9c20e1/benchmarks/benchmark_abstract.ml#L88-L92)

The [Lean spec](LeanGen/Examples/Strymonas/Benchmarks/Spec.lean) operates on a list.

```lean
def sumOfSquares (xs : List UInt32) : UInt32 :=
  xs
    |>.map (fun x => x * x)
    |>.foldl (· + ·) 0
```

The kernel traverses an array. Its result type tells `cde` which backend to use.
[Strymonas kernel](LeanGen/Examples/Strymonas/Benchmarks/Kernel.lean)

```lean
import LeanGen.Cde.Notation

open LeanGen
open scoped LeanGen.Cde

def sumOfSquares (B : Cde) (input : B.Arr UInt32) : B.Stm Unit UInt32 :=
  cde {
    let mut sum : UInt32 := 0
    for x in input do
      sum += x * x
    return sum
  }
```

For every `B : Cde`, the block is definitionally equal to the following term.

```lean
B.newRef (B.u32 0) fun sum =>
  B.seq
    (B.forArray input fun x => B.addAssign sum (B.mul x x))
    (B.ret (B.dref sum))
```

In a block, `let x := e` captures the current value of `e`. A `let mut` local can
be read by name and updated with `:=` or `+=`, including inside nested scopes.
Use `for i in [lo:hi] do` and `xs[i]` for indexed loops with an exclusive upper
bound. Blocks also support `while`, `if`/`else`, calls to Lean kernel helpers,
and a final `return`. [Notation](LeanGen/Cde/Notation.lean)

The C interpretation emits the equivalent of this loop.

```c
uint32_t sum = 0;
for (size_t i = 0; i < n; ++i) {
  const uint32_t x = input[i];
  sum += (uint32_t)((uint64_t)x * x);
}
return sum;
```

The semantic interpreter reads a Lean `Array UInt32`. The [proof](LeanGen/Examples/Strymonas/Benchmarks/Correctness.lean)
relates the kernel on `xs.toArray` to the spec on the original list.

```lean
(xs |>.toArray |> Kernel.sumOfSquares Semantics.backend |> Semantics.execute) =
  some (Spec.sumOfSquares xs)
```

Arithmetic is modular UInt32. In an index position, `cde` accepts literals below
`2^32`. Use `B.index n fits` for a larger index with a proof of `n < USize.size`.
For a computed `Nat`, `B.index? n` returns
`none` on overflow. Generated C checks that the target's `size_t` can represent every index literal.

Lean tests use Plausible to generate
and shrink inputs, execute the compiled C, and compare with the spec:

```text
input → lower → compiled C → liftResult → compare with spec input
```

The tests also exercise both adapters with a `List Nat → Nat` spec. Generated C
is checked at `-O0`, `-O2`, and with address/undefined-behavior sanitizers.
With the pinned Lean toolchain and a C compiler installed:

```sh
lake build
lake exe lean-gen-demo  # writes all 13 example functions to build/example/kernel.c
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
`filtersMegamorphic`. Our reductions use modular `UInt32` arithmetic. The upstream C
benchmarks use a signed 64-bit accumulator. [Strymonas benchmark suite](https://arxiv.org/pdf/2412.15768#page=41)

Licensed under the [MIT License](LICENSE). Upstream attribution and license text
are in [NOTICE](NOTICE).
