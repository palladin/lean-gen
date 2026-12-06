import LeanGen.Testing.Differential
import LeanGenTests.Scalars
import LeanGenTests.Memory
import LeanGenTests.Procedures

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
  List.range 65 |>.map UInt32.ofNat,
  List.range 100 |>.map (fun i => (i % 10).toUInt32)]

/-- The high-level input is a Lean list. Lowering supplies a C array plus length;
the result is already UInt32, so lifting is the identity. -/
private def arrayProperty (compiled : CCall.Compiled) (index : Nat) (spec : List UInt32 → UInt32) :
    Differential (List UInt32) UInt32 CCall.U32ArrayArgs UInt32 where
  spec := spec
  adapter := { lower := CCall.U32ArrayArgs.ofList index, liftResult := Except.ok }
  invokeMany := compiled.invokeMany

/-- The first entry in the word-array batch is the original UInt32 sum of squares. -/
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

private def checkNaturalAdapter (compiled : CCall.Compiled) (mode : CCall.CompilerMode)
    (config : Configuration) : IO Nat := do
  let _ : Plausible.Arbitrary (List Nat) := ⟨naturalInputGenerator⟩
  let test := naturalProperty compiled
  let report ← test.run config
    #[[], [0], [1, 2, 3, 4], [UInt32.size, UInt32.size + 1, UInt32.size + 2],
      [2 * UInt32.size + 4, 3 * UInt32.size + 6]]
  checkReport "sum_squares (Nat adapter)" compiled CCall.encode mode config test report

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

/-- Prefixes of the v2.1.1 driver patterns. The right-hand vLo has all ten entries. -/
private def wordPairInputs : Array (List UInt32 × List UInt32) :=
  let periodic := fun n => List.range n |>.map (fun i => (i % 10).toUInt32)
  let ramp := fun n => List.range n |>.map Nat.toUInt32
  let v := periodic 100
  let vHi := periodic 40
  let vLo := periodic 10
  let vFaZ := ramp 16
  let vZaF := ramp 32
  #[(vHi, vLo), (vHi, vHi), (vFaZ, vFaZ), (vZaF, vZaF), (v, vHi), (v, vLo),
    ([], []), ([], [8]), ([9], []), ([2], [3]), ([1, 2], [3, 4, 5]), ([3, 4, 5], [1, 2]),
    ([1, 2, 3, 4, 5], [7]), ([8, 9], [0, 5]), ([7, 8, 9], [5, 6]),
    ([7, 7, 9, 7, 8], [5, 6, 5, 7, 8]), ([0xffffffff, 1], [1, 0xffffffff, 7])]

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
def pairProperty {α : Type} (compiled : CCall.Compiled (CCall.PairArgs α))
    (index : Nat) (spec : List α → List α → UInt32) :
    Differential (List α × List α) UInt32 (CCall.PairArgs α) UInt32 where
  spec := fun (xs, ys) => spec xs ys
  adapter := { lower := CCall.PairArgs.ofLists index, liftResult := .ok }
  invokeMany := compiled.invokeMany

private def checkPairs (directory : System.FilePath) (mode : CCall.CompilerMode) (config : Configuration)
    (element : CCall.Element) [ToString element.scalar.denote] [Repr element.scalar.denote]
    [Plausible.Shrinkable element.scalar.denote] (generator : Plausible.Gen (List element.scalar.denote))
    (examples : Array (PairExample (.scalar element.scalar)))
    (inputs : Array (List element.scalar.denote × List element.scalar.denote)) : IO Nat := do
  let _ : Plausible.Arbitrary (List element.scalar.denote × List element.scalar.denote) :=
    ⟨do return (← generator, ← generator)⟩
  let compiled ← examples |>.map (fun e => (e.name, e.program))
    |> CCall.compilePairs directory mode element
  let mut count := 0
  for (e, i) in examples.zipIdx do
    let test := pairProperty compiled i e.spec
    let report ← test.run config inputs
    count := count + (← checkReport e.name compiled CCall.encodePairs mode config test report)
  return count

/-- Exercise the same take kernels with budgets that end before or inside the second row. -/
private def takeFixtures : Array (PairExample .u32) := Id.run do
  let mut cases := #[]
  for limit in ([0, 5] : List USize) do
    cases := cases.push ⟨s!"flat_map_take_{limit}", Benchmarks.Spec.flatMapTakeUpTo limit.toNat,
      fun C => Benchmarks.Kernel.flatMapTakeUpTo C (C.index limit.toNat limit.toNat_lt_size)⟩
    cases := cases.push ⟨s!"zip_flat_flat_{limit}", Benchmarks.Spec.zipFlatFlatUpTo limit.toNat,
      fun C => Benchmarks.Kernel.zipFlatFlatUpTo C (C.index limit.toNat limit.toNat_lt_size)⟩
  return cases

/-- Exercise unsigned bitwise AND on pairs of full-width words from the existing generator. -/
private def bitwiseAndFixture : PairExample .u32 where
  name := "cart_bitwise_and"
  spec := fun xs ys => xs |>.flatMap (fun x => ys.map (fun y => x &&& y)) |>.sum
  program := fun C {_ _} xs ys => Benchmarks.Kernel.sumRows C xs ys C.logAnd

example (x y : UInt32) :
    (Semantics.backend.logAnd (Semantics.backend.u32 x) (Semantics.backend.u32 y)) () =
      .ok (x &&& y) := rfl

/-- An empty input makes its head read fail. Both orientations of `cond` must skip that read. -/
private def firstAvailable : PairExample .u32 where
  name := "first_available"
  spec := fun xs ys => xs.headD (ys.headD 0)
  program C {n m} xs ys :=
    let zero := C.index 0
    C.ret (C.cond (C.indexLt zero (C.dim n)) (C.getAtIndex xs zero)
      (C.cond (C.indexEq (C.dim m) zero) (C.u32 0) (C.getAtIndex ys zero)))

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
        |> checkReport sample.name compiled CCall.encode mode config test
      count := count + checked
    let closedConfig := { config with numTests := 0 }
    for (sample, i) in closedExamples |>.zipIdx do
      let test : Differential Unit UInt32 CCall.U32ArrayArgs UInt32 := {
        spec := sample.spec
        adapter := { lower := fun _ => .ofList (arrayExamples.size + i) [], liftResult := .ok }
        invokeMany := compiled.invokeMany }
      let report ← test.run closedConfig #[()]
      checkReport sample.name compiled CCall.encode mode closedConfig test report |> discard
    let words ← checkPairs directory mode config .word inputGenerator
      (wordPairs ++ takeFixtures ++ #[bitwiseAndFixture, firstAvailable]) wordPairInputs
    let bytes ← checkPairs directory mode config .byte (Plausible.Gen.listOf byte) bytePairs bytePairInputs
    let naturalChecked ← checkNaturalAdapter compiled mode { config with seed := seed + 1 }
    let scalarChecked ← checkScalars directory mode config
    let memoryChecked ← Memory.check directory mode config
    let proceduresChecked ← Procedures.check directory mode config
    IO.println (s!"{mode.name}: {count} unary + {words} word-pair + {bytes} byte-pair + {closedExamples.size} closed + " ++
      s!"{naturalChecked} Nat adapter + {scalarChecked} typed scalar + {memoryChecked} memory + " ++
      s!"{proceduresChecked} procedure checks passed (compiled C vs Lean specs, Plausible seed {seed})")

end LeanGenTests
