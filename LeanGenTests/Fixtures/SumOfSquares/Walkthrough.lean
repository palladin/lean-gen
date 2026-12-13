import LeanGenTests.Fixtures.SumOfSquares.Kraken

/-!
# Reading the sum-of-squares diagram

Follow the three equality signs in the README from left to right.

1. `sumOfSquaresProc_correct` connects the Lean specification to the Cde evaluator.
2. `AArch64.compileKernel_correct` connects that evaluator to the generated Kraken
   program for every successfully compiled kernel under its call assumptions.
3. `sumOfSquares_optimization_correct` relates the generated program to a handwritten
   Kraken loop. The optimization proof compares two machine programs directly.

The dotted arrow is a separate check. On AArch64, `lake test` assembles both
programs and compares each native result with the specification on the same inputs.
The code below uses the actual definitions from this directory.
-/

set_option autoImplicit false

namespace LeanGenTests.Fixtures.SumOfSquares.Walkthrough
open LeanGen
open LeanGen.AArch64 (ArrayKernelCorrect ArrayRefinement)

/-! ## Specification and kernel

`Spec.lean` maps each input to its square and folds with addition.
The diagram uses UInt64 throughout. The Strymonas benchmark forms each
product in Int32 before adding it to an Int64 accumulator.
-/

example : Spec.sumOfSquares ([1, 2, 3] : List UInt64) = 14 := by decide
example : Spec.sumOfSquares ([65_536] : List UInt64) = 4_294_967_296 := by decide

/-!
In `Kernel.lean`, the `cde` block initializes the sum, visits each element and
returns the sum. The dimension `n` comes from the array type. The region `.empty`
means there are no enclosing local cells. The following two expansions hold
by definition for every backend.
-/

private def expanded (C : Cde) {n : Cde.Dim} (input : C.Exp .empty (.array n .u64)) :
    C.Stm .empty .u64 :=
  C.withLocal (C.lit (k := .u64) 0) fun sum =>
    C.seq
      (C.forArray (C.weaken input) fun x => C.addAssign sum (C.mul x x))
      (C.ret (C.dref sum))

example (C : Cde) {n : Cde.Dim} (xs : C.Exp .empty (.array n .u64)) :
    Kernel.sumOfSquares C xs = expanded C xs := rfl

-- The local is a pointer to a fresh cell. The loop index carries its bound.
example (C : Cde) {n : Cde.Dim} (xs : C.Exp .empty (.array n .u64)) :
    expanded C xs =
      C.newRef (C.lit (k := .u64) 0) fun p =>
        C.seq
          (C.forFin n fun i =>
            C.letL (C.arrayGet' (C.weaken xs) i) fun x =>
              C.store p (C.add (C.load p) (C.mul x x)))
          (C.ret (C.load p)) := rfl

/-! ## Evaluation and compilation

`Correctness.lean` proves that every input array succeeds with the specified sum.
The compiler receives only the exported name and the kernel. `Reference.lean`
extracts the instruction list from the compiled module.
-/

example (xs : Array UInt64) :
    Semantics.evalKernel Kernel.sumOfSquaresProc xs = .ok (Spec.sumOfSquares xs.toList) :=
  sumOfSquaresProc_correct xs

example : AArch64Cde.compileKernel "sum_squares_u64" Kernel.sumOfSquaresProc =
    .ok KrakenProof.reference :=
  KrakenProof.compiled_module

/-!
The model starts with the length in x0 and the address of the first word in x1.
The execution budget below is for this concrete input. The proof in `Kraken.lean`
covers arbitrary valid inputs without fixing a step count.
-/

private def runThree : Except String UInt64 := do
  let bytes := ([1, 2, 3] : List UInt64).flatMap UInt64.toBytes
  let start := AArch64.machine { X0 := 3, X1 := 0x100 } (bytes.At 0x100)
  let final ← KrakenProof.reference.execute "sum_squares_u64" start 300
  return final.regs.X0

#guard runThree.toOption == some 14

example : ArrayKernelCorrect Kernel.sumOfSquaresProc "sum_squares_u64" 96 :=
  KrakenProof.sumOfSquares_kernel_correct

/-! ## Two implementations of the loop

The reference saves the length, base address, sum and index at stack offsets
0, 8, 16 and 24. It exits when the index reaches the length. Otherwise it loads
the word at base + 8 × index, squares it and adds it to the saved sum.

`Optimized.lean` keeps the remaining count in x0, the next address in x1 and the
sum in x2. The empty case skips the load. Each iteration advances x1 by eight
bytes, updates x2 with `madd` and decrements x0. The final sum returns in x0.

`Simulation.lean` pairs loop iterations at the same input index. Both sums wrap
modulo 2^64. The reference needs 96 bytes of aligned stack space and the optimized
loop needs none. Both preserve the caller's memory and callee-saved registers.
-/

example : ArrayRefinement KrakenProof.program Optimized.program 96 0 :=
  sumOfSquares_optimization_correct

/-!
`KrakenProof.sumOfSquares_optimized_spec` combines the three proofs.
To inspect the current assembly in Lean, evaluate `KrakenProof.reference.render`
and `AArch64.Module.render #[Optimized.function]` here.

The native check is `checkOptimization` in LeanGenTests/Differential.lean.
Plausible generates and shrinks lists. The adapter passes the kernel an array
and compares the returned word directly with `Spec.sumOfSquares`. To replay
with a chosen seed and sample count, run `lake test -- 42 160`.
-/

end LeanGenTests.Fixtures.SumOfSquares.Walkthrough
