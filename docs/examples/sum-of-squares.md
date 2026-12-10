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
supplies the operations used by the `cde` block. In `C.Stm .closed .u64`,
`.closed` means there are no enclosing local cells. The result type `.u64`
denotes Lean `UInt64` and lowers to LLVM `i64`.
[Object types](../../LeanGen/Cde/Ty.lean) · [Benchmark kernels](../../LeanGen/Examples/Strymonas/Benchmarks/Kernel.lean)

```lean
def Kernel.sumOfSquares (C : Cde) {n} (input : C.Exp .closed (.array n .u64)) :
    C.Stm .closed .u64 :=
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
def desugared (C : Cde) {n} (input : C.Exp .closed (.array n .u64)) :
    C.Stm .closed .u64 :=
  C.withLocal (C.lit (k := .u64) 0) fun sum =>
    C.seq
      (C.forArray (C.weaken input) fun x =>
        C.addAssign sum (C.mul x x))
      (C.ret (C.dref sum))

example (C : Cde) {n} (xs : C.Exp .closed (.array n .u64)) :
    Kernel.sumOfSquares C xs = desugared C xs := rfl
```

<details>
<summary>Expand the loop and assignment into primitive operations</summary>

```lean
def primitives (C : Cde) {n} (input : C.Exp .closed (.array n .u64)) :
    C.Stm .closed .u64 :=
  C.newRef (C.lit (k := .u64) 0) fun p =>
    C.seq
      (C.forFin n fun i =>
        C.letL (C.arrayGet' (C.weaken input) i) fun x =>
          C.store p (C.add (C.load p) (C.mul x x)))
      (C.ret (C.load p))

example (C : Cde) {n} (xs : C.Exp .closed (.array n .u64)) :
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

## Compiling and evaluating the IR

The named kernel packages this loop with one read-only array parameter.
`compileKernel` lowers it to a program containing a `Lean.IR` declaration and
typed native primitives. `LLVM.Eval.execute` interprets that program.
The general compiler theorem applies directly to the kernel.
[Kernel](../../LeanGen/Examples/Strymonas/Benchmarks/Kernel.lean) ·
[Compiler correctness](../../LeanGen/LLVM/KernelPreservation.lean)

```lean
def squares := Examples.Strymonas.Benchmarks.Kernel.sumOfSquaresProc 0

def compiledSquares := LLVMCde.compileKernel "sum_squares_u64" squares

example : LLVM.Preservation.KernelCorrect squares :=
  LLVM.Preservation.kernel_correct squares

def assembly : IO String := do
  (← IO.ofExcept compiledSquares).toLLVM
```

On a 64-bit target, `%0` is the length and `%1` is the data pointer.
The following function comes from the example bitcode after LLVM's `mem2reg`,
`instcombine` and `simplifycfg` passes. The two `phi` instructions at `jp_1`
carry the sum and the index. Both start at zero. Each iteration loads one
element, adds its square, increments the index, and jumps back to `jp_1`.
An empty array takes the exit on the first check.

```llvm
define i64 @sum_squares_u64(i64 %0, ptr %1) #0 {
entry:
  br label %jp_1

jp_1:
  %.0 = phi i64 [ 0, %entry ], [ %6, %case_u8_default ]
  %varx4.0 = phi i64 [ 0, %entry ], [ %7, %case_u8_default ]
  %2 = icmp ult i64 %varx4.0, %0
  %cond = icmp eq i1 %2, false
  br i1 %cond, label %case_u8_Bool.false_0, label %case_u8_default

case_u8_default:
  %3 = getelementptr i64, ptr %1, i64 %varx4.0
  %4 = load i64, ptr %3, align 8
  %5 = mul i64 %4, %4
  %6 = add i64 %.0, %5
  %7 = add i64 %varx4.0, 1
  br label %jp_1

case_u8_Bool.false_0:
  ret i64 %.0
}
```

The `mul i64` and `add i64` instructions wrap modulo `2^64`, matching
`UInt64`. A successful IR execution returns the same decoded value as the
source evaluator and restores the caller's memory. The theorem requires the
target validator to accept the module and the input buffer to fit its
address width. [Definition of agreement](../../LeanGen/LLVM/Correctness.lean)

## Testing the compiled kernel

Plausible generates and shrinks lists of Lean inputs. The adapter converts each
list to an array. The native runner passes its length and data pointer to the
same `squares` procedure used in the theorem. `compiled.invokeMany` runs a batch.
Here the native result already has the spec's output type, so `Except.ok` passes the
`UInt64` through for comparison with `Spec.sumOfSquares`.
[Native invocation](../../LeanGen/Testing/NativeCall.lean) · [Differential testing](../../LeanGen/Testing/Differential.lean)

```lean
def checkNative (dir : System.FilePath) : IO Bool := do
  let compiled ← NativeCall.compileProc dir {name := "O2", flags := #["-O2"]} "sum_squares_u64" (squares LLVMCde.top)
  let test : Differential (List UInt64) UInt64 _ _ := {
    spec := Spec.sumOfSquares
    adapter := ⟨List.toArray, Except.ok⟩
    invokeMany := compiled.invokeMany }
  let report ← test.run {} #[[], [1, 2, 3], [65_536]]
  return report.failure.isNone

#eval checkNative "build/example"  -- true
```

The suite also exercises input and output adaptation with a `List Nat → Nat`
spec. It tests the bitcode compiled by Clang at `-O0`, at `-O2`, and with address and undefined
behavior sanitizers. After setting up the LLVM toolchain described in the README,
run these commands from the repository root. [Test suite](../../LeanGenTests/Differential.lean)

```sh
lake build
lake exe lean-gen-demo  # writes build/example/kernel.bc
lake test
lake test -- 42 160     # use seed 42 and 160 random samples per property
```

A failed native call or spec mismatch reports the executable and request paths. To
replay those inputs, run the executable with the request path as its only argument.
