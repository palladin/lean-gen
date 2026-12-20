import Plausible.Arbitrary
import Plausible.Shrinkable

/-! Differential checking of an ordinary Lean specification and an external call.
Plausible supplies Lean input generation and shrinking. The semantic interpreter
does not participate in this executable oracle. -/

set_option autoImplicit false

namespace LeanGen.Testing

variable {Input Output Args Result : Type}

/-- Adapt the specification's input/output types to a low-level calling interface. -/
structure Adapter (Input Output Args Result : Type) where
  lower : Input → Args
  liftResult : Result → Except String Output

/-- A reusable differential property. `invokeMany` calls compiled object code. -/
structure Differential (Input Output Args Result : Type) where
  spec : Input → Output
  adapter : Adapter Input Output Args Result
  invokeMany : Array Args → IO (Array Result)

/-- A failing Lean input, together with the spec result and observed kernel result. -/
structure Mismatch (Input Output : Type) where
  input : Input
  expected : Output
  actual : Except String Output
  deriving Repr

/-- Reproducible property-test configuration. Shrinking has an explicit budget. -/
structure Configuration where
  seed : Nat := 0x5EED
  numTests : Nat := 160
  maxSize : Nat := 64
  maxShrinks : Nat := 100
  deriving Repr

structure Report (Input Output : Type) where
  /-- Initial inputs compared with the spec, including a mismatch but excluding shrink attempts. -/
  checked : Nat
  shrinks : Nat := 0
  failure : Option (Mismatch Input Output) := none

/-- Run a Plausible generator with a private seed; do not mutate global RNG state. -/
def sample (generator : Plausible.Gen Input) (seed size : Nat) : IO Input :=
  let result := generator
    |> (StateT.run · ⟨mkStdGen seed⟩)
    |> (ReaderT.run · ⟨size⟩)
  match result with
  | .error (.genError message) => throw (IO.userError message)
  | .ok (value, _) => pure value

namespace Differential

private def checkBatch [BEq Output] (test : Differential Input Output Args Result)
    (inputs : Array Input) : IO (Report Input Output) := do
  let actual ← inputs |>.map test.adapter.lower |> test.invokeMany
  unless actual.size == inputs.size do
    throw (IO.userError s!"Kernel invocation returned {actual.size} results for {inputs.size} inputs")
  for input in inputs, result in actual, i in [:inputs.size] do
    let expected := test.spec input
    let observed := result |> test.adapter.liftResult
    if let .ok value := observed then
      if value == expected then continue
    return { checked := i + 1, failure := some { input, expected, actual := observed } }
  return { checked := inputs.size }

/-- Compare a batch with the high-level spec after adapting inputs and outputs.
An incorrect number of results is a transport error. -/
def checkMany [BEq Output] (test : Differential Input Output Args Result)
    (inputs : Array Input) : IO (Option (Mismatch Input Output)) := do
  return (← test.checkBatch inputs).failure

private def minimize [BEq Output] [Plausible.Shrinkable Input]
    (test : Differential Input Output Args Result) :
    Nat → Mismatch Input Output → Nat → IO (Mismatch Input Output × Nat)
  | 0, failure, steps => pure (failure, steps)
  | fuel + 1, failure, steps => do
    let candidates := failure.input |> Plausible.Shrinkable.shrink |>.toArray
    if candidates.isEmpty then return (failure, steps)
    match ← test.checkMany candidates with
    | none => return (failure, steps)
    | some smaller => minimize test fuel smaller (steps + 1)

/-- Check explicit boundary cases and Plausible-generated Lean values, then use
Plausible's shrinker on a mismatch. This is executable testing, not a proof. -/
def run [BEq Output] [Plausible.Arbitrary Input] [Plausible.Shrinkable Input]
    (test : Differential Input Output Args Result) (config : Configuration := {})
    (examples : Array Input := #[]) : IO (Report Input Output) := do
  let generated ← List.replicate config.numTests ()
    |>.mapM (fun _ => Plausible.Arbitrary.arbitrary (α := Input))
    |> (sample · config.seed config.maxSize)
  let inputs := examples ++ (generated |>.toArray)
  let report ← test.checkBatch inputs
  let some failure := report.failure | return report
  let (failure, shrinks) ← minimize test config.maxShrinks failure 0
  return { report with shrinks, failure := some failure }

end Differential
end LeanGen.Testing
