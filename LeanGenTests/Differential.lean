import LeanGen.Testing.Differential
import LeanGenTests.CCall

set_option autoImplicit false

namespace LeanGenTests

open LeanGen LeanGen.Examples.Strymonas LeanGen.Testing

/-- Mix full-width words, small values, and numeric boundaries. -/
def word : Plausible.Gen UInt32 := do
  let choice ← Plausible.Gen.choose Nat 0 3 (by decide)
  match choice.val with
  | 0 =>
    Plausible.Gen.elements [0, 1, 2, 65535, 65536, 2147483647, 2147483648, 4294967295]
      (by decide)
  | 1 =>
    let x ← Plausible.Gen.choose Nat 0 31 (by decide)
    return UInt32.ofNat x.val
  | _ =>
    let x ← Plausible.Gen.choose Nat 0 (UInt32.size - 1) (by decide)
    return UInt32.ofNat x.val

def inputGenerator : Plausible.Gen (List UInt32) :=
  Plausible.Gen.listOf word

def boundaryInputs : Array (List UInt32) := #[
  [], [0], [1], [1, 2, 3], [6, 7, 8, 9], [4294967295], [2147483648],
  [0, 1, 2, 3, 65535, 65536, 2147483647, 2147483648, 4294967294, 4294967295],
  List.range 65 |>.map UInt32.ofNat]

/-- The high-level input is a Lean list. Lowering supplies a C array plus length;
the result is already UInt32, so lifting is the identity. -/
private def arrayProperty (compiled : CCall.Compiled) (index : Nat) (spec : List UInt32 → UInt32) :
    Differential (List UInt32) UInt32 CCall.U32ArrayArgs UInt32 where
  spec := spec
  adapter := { lower := CCall.U32ArrayArgs.ofList index, liftResult := Except.ok }
  invokeMany := compiled.invokeMany

/-- The first entry in the demo's ABI is the original sum-of-squares example. -/
def property (compiled : CCall.Compiled) :
    Differential (List UInt32) UInt32 CCall.U32ArrayArgs UInt32 :=
  arrayProperty compiled 0 Benchmarks.Spec.sumOfSquares

/-- A high-level Nat specification with explicit modular observation. Its input
can exceed the C word size; lowering and output lifting are both non-identity. -/
def naturalSpec (xs : List Nat) : Nat :=
  xs
    |>.map (fun x => x * x)
    |>.foldl (· + ·) 0
    |> (· % UInt32.size)

def naturalInputGenerator : Plausible.Gen (List Nat) :=
  Plausible.Gen.listOf do
    let high ← Plausible.Gen.choose Nat 0 3 (by decide)
    let low ← word
    return high.val * UInt32.size + low.toNat

def naturalProperty (compiled : CCall.Compiled) :
    Differential (List Nat) Nat CCall.U32ArrayArgs UInt32 where
  spec := naturalSpec
  adapter := {
    lower := fun xs => xs |>.map UInt32.ofNat |> CCall.U32ArrayArgs.ofList 0
    liftResult := fun raw => raw |>.toNat |> Except.ok }
  invokeMany := compiled.invokeMany

private def checkReport {Input Output : Type} [Repr Input] [Repr Output]
    (name : String) (compiled : CCall.Compiled) (mode : CCall.CompilerMode) (config : Configuration)
    (test : Differential Input Output CCall.U32ArrayArgs UInt32)
    (report : Report Input Output) : IO Nat := do
  if let some failure := report.failure then
    let request := compiled.executable.withFileName "failure.txt"
    #[failure.input |> test.adapter.lower] |> CCall.encode |> IO.FS.writeFile request
    IO.FS.writeFile (compiled.executable.withFileName "failure-details.txt")
      s!"kernel={name}, seed={config.seed}, samples={config.numTests}, mode={mode.name}\n{repr failure}\n"
    throw (IO.userError (s!"{name} disagrees with the Lean spec after {report.shrinks} shrinks" ++
      s!"\n{repr failure}\nExecutable: {compiled.executable}\nRequest: {request}"))
  return report.checked

private def checkNaturalAdapter (compiled : CCall.Compiled) (mode : CCall.CompilerMode)
    (config : Configuration) : IO Nat := do
  let _ : Plausible.Arbitrary (List Nat) := ⟨naturalInputGenerator⟩
  let test := naturalProperty compiled
  let report ← test.run config
    #[[], [0], [1, 2, 3, 4], [UInt32.size, UInt32.size + 1, UInt32.size + 2],
      [2 * UInt32.size + 4, 3 * UInt32.size + 6]]
  checkReport "sum_squares (Nat adapter)" compiled mode config test report

/-- Exercise the new IO comparator and Plausible shrinking against real C using
a deliberately false spec. An always-off-by-one oracle must fail even on []. -/
def checkFailureDetection (compiled : CCall.Compiled) : IO Unit := do
  let test := { property compiled with spec := fun xs => Benchmarks.Spec.sumOfSquares xs + 1 }
  let _ : Plausible.Arbitrary (List UInt32) := ⟨inputGenerator⟩
  let report ← test.run { numTests := 0 } #[[1, 2, 3]]
  let some failure := report.failure
    | throw (IO.userError "Differential checker accepted a deliberately false spec")
  unless failure.input.isEmpty && report.shrinks > 0 do
    throw (IO.userError "Differential checker did not shrink the mismatch to []")

def run (seed : Nat := 0x5EED) (numTests : Nat := 160) : IO Unit := do
  let directory : System.FilePath := "build/differential"
  let _ : Plausible.Arbitrary (List UInt32) := ⟨inputGenerator⟩
  for mode in CCall.compilerModes do
    let compiled ← CCall.compile directory mode kernels
    checkCCall directory mode compiled
    checkFailureDetection compiled
    let config : Configuration := { seed, numTests }
    let mut count := 0
    for (sample, i) in arrayExamples |>.zipIdx do
      let test := arrayProperty compiled i sample.spec
      let checked ← (← test.run config boundaryInputs)
        |> checkReport sample.name compiled mode config test
      count := count + checked
    let closedConfig := { config with numTests := 0 }
    for (sample, i) in closedExamples |>.zipIdx do
      let test : Differential Unit UInt32 CCall.U32ArrayArgs UInt32 := {
        spec := sample.spec
        adapter := { lower := fun _ => .ofList (arrayExamples.size + i) [], liftResult := .ok }
        invokeMany := compiled.invokeMany }
      let report ← test.run closedConfig #[()]
      checkReport sample.name compiled mode closedConfig test report |> discard
    let naturalChecked ← checkNaturalAdapter compiled mode { config with seed := seed + 1 }
    IO.println (s!"{mode.name}: {count} array + {closedExamples.size} closed + " ++
      s!"{naturalChecked} Nat adapter checks passed (compiled C vs Lean specs, Plausible seed {seed})")

end LeanGenTests
