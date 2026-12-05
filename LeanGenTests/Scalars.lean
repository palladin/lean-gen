import LeanGenTests.CCall
import LeanGen.Examples.MixedScalars.Correctness

set_option autoImplicit false

namespace LeanGenTests

open LeanGen LeanGen.Testing
open scoped LeanGen.Cde

private def edges {α : Type} (k : Cde.Scalar α) : List α :=
  let sign := 2 ^ (k.width - 1)
  let bits := [0, 1, 2, sign - 1, sign, sign + 1, 2 * sign - 2, 2 * sign - 1]
  let extra := match k.intType?, k.width with
    | some _, _ => [127, 128, 255, 256, 32768, 65535, 65536, 2^32, 2^53 + 1]
    | none, 32 => [0x34000000, 0x3f000000, 0xbf800000, 0x5f000000, 0x5f800000,
        0x7f7fffff, 0x7f800000, 0xff800000, 0x7fc00042]
    | none, _ => [0x3cb0000000000000, 0x3fe0000000000000, 0x3ff0000010000000,
        0x3ff0000010000001, 0xbff0000000000000, 0x43dfffffffffffff, 0x43e0000000000000,
        0x43efffffffffffff, 0x43f0000000000000, 0x7fefffffffffffff,
        0x7ff0000000000000, 0xfff0000000000000, 0x7ff8000000000042]
  (bits ++ extra) |>.map k.ofBits

private def scalarGen {α : Type} (k : Cde.Scalar α) : Plausible.Gen α := do
  let choice ← Plausible.Gen.choose Nat 0 2 (by decide)
  if choice.val == 0 then
    return ← Plausible.Gen.elements (edges k) (by simp [edges])
  let bits ← Plausible.Gen.choose Nat 0 (2 ^ k.width - 1) (Nat.zero_le _)
  return k.ofBits bits.val

private abbrev shrinkScalar {α : Type} (k : Cde.Scalar α) : Plausible.Shrinkable α :=
  ⟨fun x => Plausible.Shrinkable.shrink (k.toBits x) |>.map k.ofBits⟩

/-- Arithmetic can produce different NaN payloads. Every other bit is observable,
including the sign of a floating-point zero. Transport tests also observe NaN payloads. -/
private def observe {α : Type} (k : Cde.Scalar α) : α → Nat :=
  match k with
  | .int i => (Cde.Scalar.int i).toBits
  | .f32 => fun x => if x.isNaN then 0x7fc00000 else x.toBits.toNat
  | .f64 => fun x => if x.isNaN then 0x7ff8000000000000 else x.toBits.toNat

private def lastValue {α : Type} [OfNat α 0] (B : Cde) [CdeEx.Num B α]
    (input : B.Arr α) : B.Stm Unit α :=
  cde {
    let mut last : α := 0
    for x in input do last := x
    return last
  }

private def arithmetic {α : Type} [OfNat α 0] (B : Cde) [CdeEx.Num B α]
    (input : B.Arr α) : B.Stm Unit α :=
  cde {
    let mut acc : α := 0
    for x in input do
      if x < acc then acc := acc - x
      else if x == acc then acc := -x
      else acc += x * x
    return acc
  }

private def divide {α : Type} [OfNat α 0] [Cde.HasScalar α] (B : Cde) [CdeEx B]
    (input : B.Arr α) : B.Stm Unit α :=
  cde {
    let mut acc : α := 0
    for i in [:B.arrayLen input] do
      if i == 0 then acc := input[i]
      else acc := acc / input[i]
    return acc
  }

/-- With x equal to one ulp at 1, the product rounds to 1. Contracting the
multiplication and subtraction would give a nonzero result. -/
private def rounding {α : Type} [OfNat α 0] [OfNat α 1] (B : Cde) [CdeEx.Num B α]
    (input : B.Arr α) : B.Stm Unit α :=
  cde {
    let mut result : α := 0
    for x in input do result := (1 + x) * (1 - x) - 1
    return result
  }

private def convertLast {α β : Type} (src : Cde.Scalar α) (dst : Cde.Scalar β)
    (B : Cde) [CdeEx B] (input : B.Arr α) : B.Stm Unit β :=
  letI : Cde.HasScalar α := ⟨src⟩
  letI : Cde.HasScalar β := ⟨dst⟩
  cde {
    let mut last : β := CdeEx.Num.lit (B := B) (dst.ofBits 0)
    for x in input do last := CdeEx.cast B β x
    return last
  }

/-- The C result retains the destination type, so narrowing the result again cannot hide
an incorrect cast. Each input/output type pair has its own compiled C signature. -/
private def checkConversion {α β : Type} [Plausible.Arbitrary (List α)]
    [Plausible.Shrinkable α] [Repr α] (directory : System.FilePath)
    (mode : CCall.CompilerMode) (config : Configuration) (src : Cde.Scalar α) (dst : Cde.Scalar β)
    (fixed : Array (List α)) : IO Nat := do
  let name := s!"cast_{CCde.scalarName (.scalar src)}_to_{CCde.scalarName (.scalar dst)}"
  let compiled ← CCall.compileArray directory mode src dst #[(name, convertLast src dst CCde.backend)]
  let test : Differential (List α) Nat (CCall.ArrayArgs α) β := {
    spec := fun xs => xs.getLast? |>.map (src.convert dst) |>.getD (dst.ofBits 0) |> observe dst
    adapter := ⟨CCall.ArrayArgs.ofList 0, Except.ok ∘ observe dst⟩
    invokeMany := compiled.invokeMany }
  let report ← test.run config fixed
  checkReport name compiled (CCall.encodeTyped src) mode config test report

private def targets : List ((β : Type) × Cde.Scalar β) :=
  [⟨UInt8, .u8⟩, ⟨UInt16, .u16⟩, ⟨UInt32, .u32⟩, ⟨UInt64, .u64⟩,
   ⟨Int8, .i8⟩, ⟨Int16, .i16⟩, ⟨Int32, .i32⟩, ⟨Int64, .i64⟩,
   ⟨Float32, .f32⟩, ⟨Float, .f64⟩]

private structure Case (α : Type) where
  name : String
  kernel : CCde.backend.Arr α → CCde.backend.Stm Unit α
  spec : List α → α
  bits : α → Nat

private def checkFamily {α : Type} [OfNat α 0] [OfNat α 1] [Neg α] [Add α] [Sub α] [Mul α] [Div α]
    [BEq α] [LT α] [DecidableLT α] [Repr α] [Cde.HasScalar α]
    (directory : System.FilePath) (mode : CCall.CompilerMode) (config : Configuration)
    (k : Cde.Scalar α) : IO Nat := do
  let _ : Plausible.Arbitrary (List α) := ⟨Plausible.Gen.listOf (scalarGen k)⟩
  let _ : Plausible.Shrinkable α := shrinkScalar k
  let B := CCde.backend
  let cases : Array (Case α) := #[
    ⟨"identity_bits", lastValue B, (·.getLast?.getD 0), k.toBits⟩,
    ⟨"squares", Examples.Strymonas.Benchmarks.Kernel.sumOfSquares B,
      Examples.Strymonas.Benchmarks.Spec.sumOfSquares, observe k⟩,
    ⟨"arithmetic", arithmetic B, fun xs => xs |>.foldl (fun a x =>
      if x < a then a - x else if x == a then -x else a + x * x) 0, observe k⟩,
    ⟨"quotient", divide B, fun xs => xs.tail |>.foldl (· / ·) (xs.head?.getD 0), observe k⟩]
  let cases := if k.intType?.isSome then cases else cases.push
    ⟨"rounded_product", rounding B,
      fun xs => xs.getLast? |>.map (fun x => (1 + x) * (1 - x) - 1) |>.getD 0, observe k⟩
  let sample := edges k
  let constants := sample.toArray.zipIdx |>.map fun (x, i) =>
    (s!"literal_{i}", fun _ : B.Arr α => B.ret (CdeEx.Num.lit (B := B) x))
  let kernels := cases |>.map fun c => (c.name, c.kernel)
  let compiled ← CCall.compileArray directory mode k k (kernels ++ constants)
  let args := constants.zipIdx |>.map fun (_, i) => CCall.ArrayArgs.ofList (cases.size + i) []
  let results ← compiled.invokeMany args
  unless results.map k.toBits == (sample |>.map k.toBits |>.toArray) do
    let request := compiled.executable.withFileName "literal-failure.txt"
    IO.FS.writeFile request (CCall.encodeTyped k args)
    throw (IO.userError s!"Scalar literal bit mismatch ({mode.name})\nExecutable: {compiled.executable}\nRequest: {request}")
  let min := k.ofBits (2 ^ (k.width - 1))
  let ones := k.ofBits (2 ^ k.width - 1)
  let fixed := #[[], sample, [min, ones], [min, k.ofBits 0]] ++
    (sample |>.map (fun x => [x]) |>.toArray)
  let mut count := constants.size
  for (c, i) in cases.zipIdx do
    let test : Differential (List α) Nat (CCall.ArrayArgs α) α :=
      ⟨c.bits ∘ c.spec, ⟨CCall.ArrayArgs.ofList i, .ok ∘ c.bits⟩, compiled.invokeMany⟩
    let report ← test.run config fixed
    count := count + (← checkReport c.name compiled (CCall.encodeTyped k) mode config test report)
  for ⟨_, dst⟩ in targets do
    count := count + (← checkConversion directory mode config k dst fixed)
  return count

private def checkMixed (directory : System.FilePath) (mode : CCall.CompilerMode)
    (config : Configuration) : IO Nat := do
  let _ : Plausible.Arbitrary (List Int16 × List Float32) := ⟨do
    return (← Plausible.Gen.listOf (scalarGen .i16), ← Plausible.Gen.listOf (scalarGen .f32))⟩
  let _ : Plausible.Shrinkable Int16 := shrinkScalar .i16
  let _ : Plausible.Shrinkable Float32 := shrinkScalar .f32
  let compiled ← CCall.compileArrays directory mode .i16 .f32 .u64
    #[("sum_levels", Examples.MixedScalars.Kernel.sumLevels CCde.backend)]
  let test : Differential (List Int16 × List Float32) UInt64 _ UInt64 := {
    spec := fun (samples, gains) => Examples.MixedScalars.Spec.sumLevels samples gains
    adapter := ⟨CCall.PairArgs.ofLists 0, .ok⟩
    invokeMany := compiled.invokeMany }
  let report ← test.run config #[([], []), ([1], []), ([], [1.0]),
    ([-10, 7, 300, 11], [1.0, 0.5, 1.0]), ([-32768, 32767], [-1.0, 10.0]),
    ([1, 1, 1], [Float32.ofBits 0x7f800000, Float32.ofBits 0xff800000, Float32.ofBits 0x7fc00001])]
  checkReport "sum_levels" compiled (CCall.encodeArrays .i16 .f32) mode config test report

def checkScalars (directory : System.FilePath) (mode : CCall.CompilerMode)
    (config : Configuration) : IO Nat := do
  let mut count ← checkMixed directory mode config
  for run in #[checkFamily directory mode config .u8,
      checkFamily directory mode config .u16, checkFamily directory mode config .u32,
      checkFamily directory mode config .u64, checkFamily directory mode config .i8,
      checkFamily directory mode config .i16, checkFamily directory mode config .i32,
      checkFamily directory mode config .i64, checkFamily directory mode config .f32,
      checkFamily directory mode config .f64] do
    count := count + (← run)
  return count

end LeanGenTests
