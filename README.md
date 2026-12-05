# lean-gen

Tagless-final C generation in Lean, following
[Oleg Kiselyov's approach](https://okmij.org/ftp/meta-programming/tutorial/genc.html#tf).
Lean is the metalanguage: one low-level kernel has a semantic interpretation and
a C interpretation. The specification is an ordinary Lean function.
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

The [imperative kernel](LeanGen/Examples/Strymonas/Benchmarks/Kernel.lean) traverses an array.

```lean
open scoped LeanGen.Cde

def sumOfSquares (B : Cde) (input : B.Arr UInt32) : B.Stm Unit UInt32 :=
  B.withAccumulator (B.u32 0) fun sum =>
    B.forArray input fun x =>
      sum += x * x
```

These are small [helper combinators](LeanGen/Cde.lean) over the final interface:
`withAccumulator` creates a mutable local and returns its final value;
`forArray` emits an indexed loop with a bound element load. The
[scoped operators](LeanGen/Cde/Notation.lean) expand `x * x` to `B.mul x x` and
`sum += value` to `B.addAssign sum value`; `+` similarly uses `B.add`.
They generate a loop equivalent to:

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

Arithmetic is modular UInt32. `B.index n` takes a proof that `n < USize.size`.
Lean supplies it for small literals. For a computed `Nat`, `B.index? n` returns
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
