# lean-gen

Tagless-final low-level code generation in Lean, following
[Oleg Kiselyov's approach](https://okmij.org/ftp/meta-programming/tutorial/genc.html#tf).
Lean is the metalanguage. The semantic interpreter evaluates a kernel in Lean,
and the current code generator emits C from the same kernel. The specification
is an ordinary Lean function.
This package currently implements a small backend fragment.

![The sum-of-squares kernel desugars to tagless-final combinators. Lean proves its semantic result equals the spec for every input. Differential tests check the compiled C function against the same spec.](docs/lean-gen-overview.png)

The kernel in the diagram sums the squares of `[1, 2, 3]` to get `14`.
Its `cde` block expands to tagless-final operations. Lean proves that interpreting
those operations gives the specification's result for every input. Differential
tests run the compiled C on Plausible-generated inputs and compare each result
with the same Lean specification.

## Examples

| Guide | What it shows |
| --- | --- |
| [Sum of squares](docs/examples/sum-of-squares.md) | Follow the kernel in the diagram through desugaring, the equivalence proof, C generation, and a differential test. |
| [Mixed scalar types](docs/examples/mixed-scalars.md) | Scale signed 16-bit samples by floating-point gains and sum the resulting byte levels in a 64-bit accumulator. |
| [Strymonas v2 examples](docs/examples/strymonas.md) | Explore 11 microbenchmarks, from dot products to decoding, plus introductory kernels and signal-processing specs. |

Run `lake exe lean-gen-demo` to write the example functions to `build/example/kernel.c`.
Run `lake test` to check the compiled kernels against their specs.

[MIT license](LICENSE) · [Upstream attribution](NOTICE)
