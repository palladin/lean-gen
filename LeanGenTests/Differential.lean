import LeanGenTests.Kraken
import LeanGenTests.Complex
import LeanGenTests.Storage
import LeanGen.Testing.Differential
import LeanGenTests.Scalars
import LeanGenTests.Outputs
import LeanGenTests.Memory
import LeanGenTests.Procedures
import LeanGenTests.Fixtures

set_option autoImplicit false

namespace LeanGenTests

open LeanGen LeanGen.Examples.Strymonas LeanGen.Testing
open NativeCall (ArrayArgs Compiled)
open scoped LeanGen.Cde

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

private instance : Plausible.Shrinkable Int32 where
  shrink x := Plausible.Shrinkable.shrink x.toInt |>.map Int32.ofInt

def inputGenerator : Plausible.Gen (List Int32) :=
  Plausible.Gen.listOf (UInt32.toInt32 <$> word)

def boundaryInputs : Array (List Int32) := #[
  [], [0], [1], [1, 2, 3], [6, 7, 8, 9], [-1], [Int32.minValue],
  [-3, -2, -1, 0, 1], [Int32.maxValue, Int32.maxValue, 2], [Int32.minValue, -1],
  [-40_000, 40_000, -40_000], [46_340, 46_341], [65_536],
  [0, 1, 2, 3, 65_535, 65_536, Int32.maxValue, Int32.minValue, -2, -1],
  List.range 65 |>.map Int32.ofNat,
  List.range 100 |>.map (fun i => Int32.ofNat (i % 10))]

/-- The high-level input is a Lean list. The runner passes its length and a pointer to its words.
The kernel returns the full signed accumulator. -/
private def arrayProperty (compiled : Compiled (ArrayArgs Int32) Int64) (index : Nat)
    (spec : List Int32 → Int64) : Differential (List Int32) Int64 (ArrayArgs Int32) Int64 where
  spec := spec
  adapter := { lower := ArrayArgs.ofList index, liftResult := Except.ok }
  invokeMany := compiled.invokeMany

/-- A high-level Nat specification with explicit modular observation. Its input
can exceed the 32-bit kernel word. Both adapters change its representation. -/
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

def naturalProperty (compiled : Compiled (ArrayArgs UInt32) UInt32) :
    Differential (List Nat) Nat (ArrayArgs UInt32) UInt32 where
  spec := naturalSpec
  adapter := {
    lower := fun xs => xs |>.map UInt32.ofNat |> ArrayArgs.ofList 0
    liftResult := fun raw => raw |>.toNat |> Except.ok }
  invokeMany := compiled.invokeMany

private def checkNaturalAdapter (compiled : Compiled (ArrayArgs UInt32) UInt32) (runner : NativeCall.Runner)
    (config : Configuration) : IO Nat := do
  let _ : Plausible.Arbitrary (List Nat) := ⟨naturalInputGenerator⟩
  let test := naturalProperty compiled
  let report ← test.run config
    #[[], [0], [1, 2, 3, 4], [UInt32.size, UInt32.size + 1, UInt32.size + 2],
      [2 * UInt32.size + 4, 3 * UInt32.size + 6]]
  checkReport "sum_squares_u32 (Nat adapter)" compiled runner config test report

/-- Exercise the IO comparator and Plausible shrinking against a compiled kernel using
a deliberately false spec. An always-off-by-one oracle must fail even on []. -/
def checkFailureDetection (compiled : Compiled (ArrayArgs Int32) Int64) : IO Unit := do
  let test := arrayProperty compiled 0 fun xs => Benchmarks.Spec.sumOfSquares xs + 1
  let _ : Plausible.Arbitrary (List Int32) := ⟨inputGenerator⟩
  let report ← test.run { numTests := 0 } #[[1, 2, 3]]
  let some failure := report.failure
    | throw (IO.userError "Differential checker accepted a deliberately false spec")
  unless failure.input.isEmpty && report.shrinks > 0 do
    throw (IO.userError "Differential checker did not shrink the mismatch to []")

/-- Prefixes of the v2.1.1 driver patterns. The right-hand vLo has all ten entries. -/
private def wordPairInputs : Array (List Int32 × List Int32) :=
  let periodic := fun n => List.range n |>.map (fun i => Int32.ofNat (i % 10))
  let ramp := fun n => List.range n |>.map Int32.ofNat
  let v := periodic 100
  let vHi := periodic 40
  let vLo := periodic 10
  let vFaZ := ramp 16
  let vZaF := ramp 32
  #[(vHi, vLo), (vHi, vHi), (vFaZ, vFaZ), (vZaF, vZaF), (v, vHi), (v, vLo),
    ([], []), ([], [8]), ([9], []), ([2], [3]), ([1, 2], [3, 4, 5]), ([3, 4, 5], [1, 2]),
    ([1, 2, 3, 4, 5], [7]), ([8, 9], [0, 5]), ([7, 8, 9], [5, 6]),
    ([7, 7, 9, 7, 8], [5, 6, 5, 7, 8]), ([-1, 1], [1, -1, 7]),
    ([-8, 9], [-7, 6]), ([-40_000, -40_000, -40_000], [40_000, 40_000, 40_000]),
    ([800_000_000, 800_000_000, 800_000_000], [1, 2, 3]),
    ([Int32.minValue, Int32.maxValue], [-1, 1])]

private def bytePairInputs : Array (List UInt8 × List UInt8) :=
  let v := List.range 100 |>.map (fun i => (i % 10).toUInt8)
  #[(v, v), ([], []), ([], [255]), ([255], []), ([0], [1]), ([1], [0]), ([0, 0], [1]),
    ([254], [255]), ([255], [254]), ([255, 0], [255, 0]), ([0, 254], [255, 0]),
    ([255, 255, 0], [254, 0, 255]), ([0, 1, 255, 0, 255, 1, 255, 255],
      [1, 0, 255, 0, 255, 255, 0, 255, 255, 255, 1])]

private def byte : Plausible.Gen UInt8 := do
  let choice ← Plausible.Gen.choose Nat 0 2 (by decide)
  if choice.val == 0 then
    Plausible.Gen.elements [0, 1, 2, 9, 253, 254, 255] (by decide)
  else Plausible.Arbitrary.arbitrary

/-- Two lists are lowered independently. The executable receives both pointers and both lengths. -/
def pairProperty {α β γ : Type} (compiled : Compiled (NativeCall.PairArgs β) γ)
    (index : Nat) (lower : List α → List β) (spec : List α → List α → γ) :
    Differential (List α × List α) γ (NativeCall.PairArgs β) γ where
  spec := fun (xs, ys) => spec xs ys
  adapter := {
    lower := fun (xs, ys) => NativeCall.PairArgs.ofLists index (lower xs, lower ys)
    liftResult := .ok }
  invokeMany := compiled.invokeMany

private def checkPairs (directory : System.FilePath) (runner : NativeCall.Runner) (config : Configuration)
    (src dst : Cde.Scalar) {α : Type} [Repr α] [Plausible.Shrinkable α]
    [Repr dst.denote] [BEq dst.denote] (lower : List α → List src.denote)
    (generator : Plausible.Gen (List α)) (examples : Array (PairExample src dst α))
    (inputs : Array (List α × List α)) : IO Nat := do
  let _ : Plausible.Arbitrary (List α × List α) := ⟨do return (← generator, ← generator)⟩
  let compiled ← examples |>.map (fun e => (e.name, e.program runner.compiler.backend))
    |> NativeCall.compileArrays directory runner src src dst
  let mut count := 0
  for (e, i) in examples.zipIdx do
    let test := pairProperty compiled i lower e.spec
    let report ← test.run config inputs
    count := count + (← checkReport e.name compiled runner config test report)
  return count

/-- Exercise the same take kernels with budgets that end before or inside the second row. -/
private def takeFixtures : Array (PairExample .i32 .i64) := Id.run do
  let mut cases := #[]
  for limit in ([0, 5] : List USize) do
    cases := cases.push ⟨s!"flat_map_take_{limit}", Benchmarks.Spec.flatMapTakeUpTo limit.toNat,
      fun C => Benchmarks.Kernel.flatMapTakeUpTo C (C.index limit.toNat limit.toNat_lt_size)⟩
    cases := cases.push ⟨s!"zip_flat_flat_{limit}", Benchmarks.Spec.zipFlatFlatUpTo limit.toNat,
      fun C => Benchmarks.Kernel.zipFlatFlatUpTo C (C.index limit.toNat limit.toNat_lt_size)⟩
  return cases

/-- Exercise unsigned bitwise AND on pairs of full-width words from the existing generator. -/
private def bitwiseAndFixture : PairExample .u32 .u32 where
  name := "cart_bitwise_and"
  spec := fun xs ys => xs |>.flatMap (fun x => ys.map (fun y => x &&& y)) |>.sum
  program C {_ _} xs ys :=
    cde {
      let mut sum : .u32 := 0
      for x in xs do
        for y in ys do
          sum += C.logAnd x y
      return sum
    }

example (x y : UInt32) :
    (Semantics.backend.logAnd (σ := .empty) (Semantics.backend.u32 x) (Semantics.backend.u32 y)) () =
      .ok (x &&& y) := rfl

/-- An empty input makes its head read fail. Both orientations of `cond` must skip that read. -/
private def firstAvailable : PairExample .u32 .u32 where
  name := "first_available"
  spec := fun xs ys => xs.headD (ys.headD 0)
  program C {n m} xs ys :=
    let zero := C.index 0
    C.ret (C.cond (C.indexLt zero (C.dim n)) (C.getAtIndex xs zero)
      (C.cond (C.indexEq (C.dim m) zero) (C.u32 0) (C.getAtIndex ys zero)))

/-- Give both AArch64 entries the same generated arrays and compare each
result with the ordinary UInt64 specification. -/
private def checkOptimization (directory : System.FilePath) (runner : NativeCall.Runner)
    (config : Configuration) : IO Nat := do
  match runner with
  | ⟨.x86_64, _⟩ => return 0
  | ⟨.aarch64, args⟩ =>
    let arm : NativeCall.Runner := ⟨.aarch64, args⟩
    let entries := Fixtures.SumOfSquares.KrakenProof.reference ++
      #[Fixtures.SumOfSquares.Optimized.function]
    let compiled ← NativeCall.compileArrayModule directory arm .u64 .u64 entries
    let _ : Plausible.Arbitrary (List UInt64) := ⟨Plausible.Gen.listOf (scalarGen .u64)⟩
    let _ : Plausible.Shrinkable UInt64 := shrinkScalar .u64
    let mut count := 0
    for (entry, i) in entries.zipIdx do
      let test : Differential (List UInt64) UInt64 (ArrayArgs UInt64) UInt64 := {
        spec := Fixtures.SumOfSquares.Spec.sumOfSquares
        adapter := ⟨ArrayArgs.ofList i, .ok⟩
        invokeMany := compiled.invokeMany }
      let report ← test.run config #[[], [0], [1, 2, 3], [0xffffffffffffffff],
        [0x100000000], [0xffffffff, 0xffffffff], List.range 129 |>.map Nat.toUInt64]
      count := count + (← checkReport entry.name compiled arm config test report)
    return count

def run (seed : Nat := 0x5EED) (numTests : Nat := 160) : IO Unit := do
  let directory : System.FilePath := (← IO.getEnv "LEAN_GEN_TEST_DIR").getD "build/differential"
  let runner ← NativeCall.runner
  KrakenModel.checkExecutable
  let _ : Plausible.Arbitrary (List Int32) := ⟨inputGenerator⟩
  let arrayExamples := arrayExamples runner.compiler
  let compiled ← arrayExamples |>.map (fun e => (e.name, e.program))
    |> NativeCall.compileArray directory runner .i32 .i64
  -- The Nat adapter observes a distinct, same-width unsigned reduction.
  let squares ← NativeCall.compileArray directory runner .u32 .u32
    #[("sum_squares_u32", Fixtures.SumOfSquares.Kernel.sumOfSquares runner.compiler.backend)]
  checkNativeCall directory runner squares
  checkFailureDetection compiled
  let config : Configuration := { seed, numTests }
  let mut count := 0
  for (sample, i) in arrayExamples |>.zipIdx do
    let test := arrayProperty compiled i sample.spec
    let checked ← (← test.run config boundaryInputs)
      |> checkReport sample.name compiled runner config test
    count := count + checked
  let fixed := { config with numTests := 0 }
  for (name, kernel, expected) in Fixtures.nullaryLoops do
    let entry ← NativeCall.compileProc directory runner name (kernel runner.compiler.top)
    let test : Differential Unit UInt32 Unit UInt32 := {
      spec := fun () => expected
      adapter := { lower := id, liftResult := .ok }
      invokeMany := entry.invokeMany }
    let report ← test.run fixed #[()]
    checkReport name entry runner fixed test report |> discard
  let words ← checkPairs directory runner config .i32 .i64 id inputGenerator
    (wordPairs ++ takeFixtures) wordPairInputs
  let bytes ← checkPairs directory runner config .i32 .i64 (List.map Benchmarks.byteWord)
    (Plausible.Gen.listOf byte) bytePairs bytePairInputs
  let unsigned ← checkPairs directory runner config .u32 .u32 id (Plausible.Gen.listOf word)
    #[bitwiseAndFixture, firstAvailable]
    (wordPairInputs.map fun (xs, ys) => (xs.map Int32.toUInt32, ys.map Int32.toUInt32))
  let naturalChecked ← checkNaturalAdapter squares runner { config with seed := seed + 1 }
  let outputChecked ← Outputs.check directory runner config
  let optimizedChecked ← checkOptimization directory runner config
  let scalarChecked ← checkScalars directory runner config
  let complexChecked ← Complex.check directory runner config
  let memoryChecked := (← Memory.check directory runner config) + (← Storage.check directory runner)
  let proceduresChecked ← Procedures.check directory runner config
  IO.println (s!"{runner.name}: {count} unary + {words + unsigned} word-pair + {bytes} byte-pair + " ++
    s!"{Fixtures.nullaryLoops.size} nullary + {outputChecked} sequence + " ++
    s!"{naturalChecked} Nat adapter + {scalarChecked} typed scalar + " ++
    s!"{complexChecked} complex and Mandelbrot + {memoryChecked} memory + " ++
    s!"{optimizedChecked} reference and optimized + {proceduresChecked} procedure checks passed (Kraken kernels vs Lean specs, Plausible seed {seed})")

end LeanGenTests
