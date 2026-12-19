import LeanGenTests.Fixtures.SumOfSquares.Correctness
import LeanGen.VerifiedCCde.KernelCorrectness

/-!
# Reading the sum-of-squares diagram

The top box shows one Cde kernel in two forms. The left column evaluates
it in Lean. The right column compiles it through a checked C syntax tree
to x86-64 Linux. Both columns use the same unsigned 64-bit arithmetic.
-/

set_option autoImplicit false

namespace LeanGenTests.Fixtures.SumOfSquares.Walkthrough
open LeanGen
open LeanGen.Semantics (Fault)
open LeanGen.VerifiedCCde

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

/-! ## Lean semantics and specification

The green equality is `sumOfSquares64_correct`. The two sides agree
for every list of 64-bit words, including when a product or sum wraps.
-/

def runLean (xs : List UInt64) :
    Except Fault UInt64 :=
  xs
    |>.toArray
    |> Semantics.array (t := .u64)
    |> Kernel.sumOfSquares Semantics.backend
    |> Semantics.execute

example (xs : List UInt64) : runLean xs = .ok (Spec.sumOfSquares xs) :=
  sumOfSquares64_correct xs

example (xs : Array UInt64) :
    Semantics.evalKernel Kernel.sumOfSquaresProc xs = .ok (Spec.sumOfSquares xs.toList) :=
  sumOfSquaresProc_correct xs

#guard (runLean [1, 2, 3]).toOption == some 14

/-! ## Checked C and the middle equality

`Kernel.sumOfSquaresProc` binds the array parameter. The compiler checks
the generated C tree for typing and for the fragment it supports.
`cSemantics` gives the C transition system for that tree in environment `E`.

The middle equality follows from `VerifiedCCde.compileKernel_correct`.
The proof below combines it with `sumOfSquaresProc_correct` through
`compileKernel_spec`. It also checks that compilation succeeds and the
loop has no runtime imports.
-/

def checkedC : Except String Checked :=
  let name := "sum_squares"
  Kernel.sumOfSquaresProc
    |> VerifiedCCde.compileKernel name

def cSemantics (E : VerifiedCC.C.EnvSpec) :=
  checkedC.map fun p =>
    VerifiedCC.C.openLTS p.source E

open VerifiedCC.C Preservation in
set_option maxHeartbeats 6500000 in
theorem checkedC_correct :
    ∃ (u : Checked) (c : Context), checkedC = .ok u ∧
      u.ast = program (c.imports.push (entry "sum_squares" word c)) c.composites ∧
      ∀ (xs : Array UInt64) (E : EnvSpec) (f : Store), f.act.body = functionBody c →
        f.act.unit = 0 → Activation f.mem.next f → Inputs f 0 [.array .u64 xs] →
        BodyRuns ⟨u.source,E⟩ (functionBody c) f (.ok (Spec.sumOfSquares xs.toList)) .u64 id
          (fun _ g => Inputs g 0 [.array .u64 xs]) := by
  have success : (checkedC.map (fun u => u.ast.functions.size)).toOption = some 1 := by
    decide +kernel
  cases h : checkedC with
  | error _ => rw [h] at success; contradiction
  | ok u =>
    rw [h] at success
    have single : u.ast.functions.size = 1 := Option.some.inj success
    obtain ⟨c,tree,proof⟩ := VerifiedCCde.compileKernel_spec (p := Kernel.sumOfSquaresProc)
      (name := "sum_squares") h (fun xs => Spec.sumOfSquares xs.toList) sumOfSquaresProc_correct
    exact ⟨u,c,rfl,tree,fun xs E f body unit act args =>
      proof xs E f body args (.noImports single unit act)⟩

/-! ## Verified C compiler

`Checked.refines` relates the linked x86-64 program to the C semantics
under the compiler's linking, loading and runtime assumptions. The object
contains the assembly and its matching Kraken model. The diagram shows
the multiply and accumulate instructions from the loop in `sum_squares`.
-/

def assembly : Except String String := do
  let p ← checkedC
  let obj ← (VerifiedCC.Compile.compileObj
    options p.ast).mapError errorMessage
  return obj.asm.print

/-! ## Native differential testing

The dotted line compares the native result with `Spec.sumOfSquares`.
`LeanGenTests/VerifiedC/Buffers.lean` checks both the direct reduction
and a linked version that calls a separate squaring function on each element.
-/

end LeanGenTests.Fixtures.SumOfSquares.Walkthrough
