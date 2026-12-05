# lean-gen

Tagless-final C generation in Lean, following
[Oleg Kiselyov's approach](https://okmij.org/ftp/meta-programming/tutorial/genc.html#tf).
Lean is the metalanguage: one low-level kernel has a semantic interpretation and
a C interpretation. The specification is an ordinary Lean function.
This package currently implements a small backend fragment.

Take the squaring and summation pattern from
[Strymonas's introductory example](https://github.com/strymonas/strymonas-ocaml/blob/3e33fcbc01f91cec58edb3c5f7db1bde3683255c/examples/TryFirst/simple_c.ml).
For the input `[1, 2, 3]`, the sum of squares is `1 + 4 + 9 = 14`.
The [Lean spec](LeanGen/Example/Spec.lean) is:

```lean
def spec (xs : List UInt32) : UInt32 :=
  xs
    |>.map (fun x => x * x)
    |>.foldl (· + ·) 0
```

The [imperative kernel](LeanGen/Example/Kernel.lean) is:

```lean
open scoped LeanGen.Cde

def kernel (B : Cde) (input : B.Arr UInt32) : B.Stm Unit UInt32 :=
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

The semantic interpreter reads a Lean `Array UInt32`. The [proof](LeanGen/Example/Correctness.lean)
relates the kernel on `input.toArray` to the spec on the original list.

```lean
Semantics.execute (kernel Semantics.backend input.toArray) = some (spec input)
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
lake exe lean-gen-demo  # writes build/example/kernel.c
lake test              # compiled-C/spec differential tests
lake test -- 42 160     # choose seed and random sample count
```

For a failed C call or spec mismatch, the test prints the executable and request
paths. Run that executable with the request path as its only argument to replay the inputs.

Licensed under the [MIT License](LICENSE). Upstream attribution and license text
are in [NOTICE](NOTICE).
