import LeanGenTests.WordPrograms
import LeanGen.Examples.MixedScalars.Correctness

set_option autoImplicit false

namespace LeanGenTests

open LeanGen LeanGen.Testing
open scoped LeanGen.Cde

private def edges (k : Cde.Scalar) : List k.denote :=
  let sign := 2 ^ (k.width - 1)
  let bits := [0, 1, 2, sign - 1, sign, sign + 1, 2 * sign - 2, 2 * sign - 1]
  let extra := match k.intType?, k.width with
    | some _, _ => [127, 128, 255, 256, 32768, 65535, 65536, 2^32, 2^53 + 1]
    | none, 32 => [0x34000000, 0x3f000000, 0xbf800000, 0x5f000000, 0x5f800000,
        0x7f7fffff, 0x7f800000, 0xff800000, 0x7fc00042, 0x7f800123, 0xff800123]
    | none, _ => [0x3cb0000000000000, 0x3fe0000000000000, 0x3ff0000010000000,
        0x3ff0000010000001, 0xbff0000000000000, 0x43dfffffffffffff, 0x43e0000000000000,
        0x43efffffffffffff, 0x43f0000000000000, 0x7fefffffffffffff,
        0x7ff0000000000000, 0xfff0000000000000, 0x7ff8000000000042,
        0x7ff0000000000123, 0xfff0000000000123]
  (bits ++ extra) |>.map k.ofBits

private def scalarGen (k : Cde.Scalar) : Plausible.Gen k.denote := do
  let choice ← Plausible.Gen.choose Nat 0 2 (by decide)
  if choice.val == 0 then
    return ← Plausible.Gen.elements (edges k) (by simp [edges])
  let bits ← Plausible.Gen.choose Nat 0 (2 ^ k.width - 1) (Nat.zero_le _)
  return k.ofBits bits.val

private abbrev shrinkScalar (k : Cde.Scalar) : Plausible.Shrinkable k.denote :=
  ⟨fun x => Plausible.Shrinkable.shrink (k.toBits x) |>.map k.ofBits⟩

/-- Arithmetic can produce different NaN payloads. Every other bit is observable,
including the sign of a floating-point zero. Transport tests also observe NaN payloads. -/
private def observe (k : Cde.Scalar) : k.denote → Nat :=
  match k with
  | .int i => (Cde.Scalar.int i).toBits
  | .f32 => fun x => if x.isNaN then 0x7fc00000 else x.toBits.toNat
  | .f64 => fun x => if x.isNaN then 0x7ff8000000000000 else x.toBits.toNat

/-- Linux i386 returns floats via x87 ST(0). Loading a signaling NaN into that register
sets the quiet bit. Predict that bit on the spec side so all returned bits are still checked. -/
private def abiReturn (target : LLVM.Target) (k : Cde.Scalar) : k.denote → k.denote :=
  let arch := (target.triple.splitOn "-").head!
  if target.triple.contains "linux" && ["i386", "i486", "i586", "i686"].contains arch then
    match k with
    | .f32 => fun x => if x.isNaN then Float32.ofBits (x.toBits ||| 0x00400000) else x
    | .f64 => fun x => if x.isNaN then Float.ofBits (x.toBits ||| 0x0008000000000000) else x
    | .int _ => id
  else id

private def lastValue {k : Cde.Scalar} (C : Cde) {n}
    (input : C.Exp .closed (.array n (.scalar k))) : C.Stm .closed (.scalar k) :=
  cde {
    let mut last : .scalar k := 0
    for x in input do last := x
    return last
  }

private def selfCompare {k : Cde.Scalar} (C : Cde) {n}
    (input : C.Exp .closed (.array n (.scalar k))) : C.Stm .closed (.scalar k) :=
  cde {
    let mut result : .scalar k := 0
    for x in input do
      if x < x then result := 2
      else if x > x then result := 3
      else if x == x then result := 1
      else result := 0
    return result
  }

private def arithmetic {k : Cde.Scalar} (C : Cde) {n}
    (input : C.Exp .closed (.array n (.scalar k))) : C.Stm .closed (.scalar k) :=
  cde {
    let mut acc : .scalar k := 0
    for x in input do
      if x < acc then acc := acc - x
      else if x == acc then acc := -x
      else acc += x * x
    return acc
  }

private def divide {k : Cde.Scalar} (C : Cde) {n}
    (input : C.Exp .closed (.array n (.scalar k))) : C.Stm .closed (.scalar k) :=
  cde {
    let mut acc : .scalar k := 0
    for i in [:C.arrayLen input] do
      if i == 0 then acc := C.getAtIndex input i
      else acc := acc / C.getAtIndex input i
    return acc
  }

/-- With x equal to one ulp at 1, the product rounds to 1. Contracting the
multiplication and subtraction would give a nonzero result. -/
private def rounding {k : Cde.Scalar} (C : Cde) {n}
    (input : C.Exp .closed (.array n (.scalar k))) : C.Stm .closed (.scalar k) :=
  cde {
    let mut result : .scalar k := 0
    for x in input do result := (1 + x) * (1 - x) - 1
    return result
  }

private def convertLast (src dst : Cde.Scalar)
    (C : Cde) {n} (input : C.Exp .closed (.array n (.scalar src))) : C.Stm .closed (.scalar dst) :=
  cde {
    let mut last : .scalar dst := C.lit (dst.ofBits 0)
    for x in input do last := C.cast dst x
    return last
  }

/-- The kernel result retains the destination type, so narrowing the result again cannot hide
an incorrect cast. Each input/output type pair has its own native ABI signature. -/
private def checkConversion (directory : System.FilePath) (mode : NativeCall.CompilerMode)
    (config : Configuration) (src dst : Cde.Scalar) [Plausible.Arbitrary (List src.denote)]
    [Plausible.Shrinkable src.denote] [Repr src.denote] (fixed : Array (List src.denote)) : IO Nat := do
  let kindName : Cde.Scalar → String
    | .int k => (if k.isSigned then "i" else "u") ++ toString k.width
    | .f32 => "f32"
    | .f64 => "f64"
  let name := s!"cast_{kindName src}_to_{kindName dst}"
  let compiled ← NativeCall.compileArray directory mode src dst #[(name, convertLast src dst LLVMCde.backend)]
  let test : Differential (List src.denote) Nat (NativeCall.ArrayArgs src.denote) dst.denote := {
    spec := fun xs => xs.getLast? |>.map (src.convert dst) |>.getD (dst.ofBits 0) |> observe dst
    adapter := ⟨NativeCall.ArrayArgs.ofList 0, Except.ok ∘ observe dst⟩
    invokeMany := compiled.invokeMany }
  let report ← test.run config fixed
  checkReport name compiled mode config test report

private def targets : List Cde.Scalar :=
  [.u8, .u16, .u32, .u64, .i8, .i16, .i32, .i64, .f32, .f64]

private structure Case (k : Cde.Scalar) where
  name : String
  kernel : LLVMCde.ArrayArg 0 (.scalar k) → LLVMCde.backend.Stm .closed (.scalar k)
  spec : List k.denote → k.denote
  bits : k.denote → Nat

private def checkFamily (directory : System.FilePath) (mode : NativeCall.CompilerMode)
    (config : Configuration) (k : Cde.Scalar) [OfNat k.denote 0] [OfNat k.denote 1]
    [Neg k.denote] [Add k.denote] [Sub k.denote] [Mul k.denote] [Div k.denote]
    [BEq k.denote] [LT k.denote] [DecidableLT k.denote] [Repr k.denote] : IO Nat := do
  let _ : Plausible.Arbitrary (List k.denote) := ⟨Plausible.Gen.listOf (scalarGen k)⟩
  let _ : Plausible.Shrinkable k.denote := shrinkScalar k
  let C := LLVMCde.backend
  let cases : Array (Case k) := #[
    ⟨"identity_bits", lastValue C, (·.getLast?.getD 0), k.toBits⟩,
    ⟨"self_compare", selfCompare C, fun xs =>
      xs.getLast? |>.map (fun x => if x == x then 1 else 0) |>.getD 0, k.toBits⟩,
    ⟨"squares", Examples.Strymonas.Benchmarks.Kernel.sumOfSquares C,
      Examples.Strymonas.Benchmarks.Spec.sumOfSquares, observe k⟩,
    ⟨"arithmetic", arithmetic C, fun xs => xs |>.foldl (fun a x =>
      if x < a then a - x else if x == a then -x else a + x * x) 0, observe k⟩,
    ⟨"quotient", divide C, fun xs => xs.tail |>.foldl (· / ·) (xs.head?.getD 0), observe k⟩]
  let cases := if k.intType?.isSome then cases else cases.push
    ⟨"rounded_product", rounding C,
      fun xs => xs.getLast? |>.map (fun x => (1 + x) * (1 - x) - 1) |>.getD 0, observe k⟩
  let sample := edges k
  let constants := sample.toArray.zipIdx |>.map fun (x, i) =>
    (s!"literal_{i}", fun _ : LLVMCde.ArrayArg 0 (.scalar k) => C.ret (C.lit x))
  let kernels := cases |>.map fun c => (c.name, c.kernel)
  let compiled ← NativeCall.compileArray directory mode k k (kernels ++ constants)
  let args := constants.zipIdx |>.map fun (_, i) => NativeCall.ArrayArgs.ofList (cases.size + i) []
  let results ← compiled.invokeMany args
  let returned := abiReturn mode.target k
  unless results.map k.toBits == (sample |>.map (k.toBits ∘ returned) |>.toArray) do
    let request := compiled.executable.withFileName "literal-failure.txt"
    IO.FS.writeFile request (compiled.encodeRequest args)
    throw (IO.userError s!"Scalar literal bit mismatch ({mode.name})\nExecutable: {compiled.executable}\nRequest: {request}")
  let min := k.ofBits (2 ^ (k.width - 1))
  let ones := k.ofBits (2 ^ k.width - 1)
  let fixed := #[[], sample, [min, ones], [min, k.ofBits 0]] ++
    (sample |>.map (fun x => [x]) |>.toArray)
  let mut count := constants.size
  for (c, i) in cases.zipIdx do
    let test : Differential (List k.denote) Nat (NativeCall.ArrayArgs k.denote) k.denote :=
      ⟨c.bits ∘ returned ∘ c.spec, ⟨NativeCall.ArrayArgs.ofList i, .ok ∘ c.bits⟩, compiled.invokeMany⟩
    let report ← test.run config fixed
    count := count + (← checkReport c.name compiled mode config test report)
  for dst in targets do
    count := count + (← checkConversion directory mode config k dst fixed)
  return count

private def checkMixed (directory : System.FilePath) (mode : NativeCall.CompilerMode)
    (config : Configuration) : IO Nat := do
  let _ : Plausible.Arbitrary (List Int16 × List Float32) := ⟨do
    return (← Plausible.Gen.listOf (scalarGen .i16), ← Plausible.Gen.listOf (scalarGen .f32))⟩
  let _ : Plausible.Shrinkable Int16 := shrinkScalar .i16
  let _ : Plausible.Shrinkable Float32 := shrinkScalar .f32
  let compiled ← NativeCall.compileArrays directory mode .i16 .f32 .u64
    #[("sum_levels", Examples.MixedScalars.Kernel.sumLevels LLVMCde.backend)]
  let test : Differential (List Int16 × List Float32) UInt64 _ UInt64 := {
    spec := fun (samples, gains) => Examples.MixedScalars.Spec.sumLevels samples gains
    adapter := ⟨NativeCall.PairArgs.ofLists 0, .ok⟩
    invokeMany := compiled.invokeMany }
  let report ← test.run config #[([], []), ([1], []), ([], [1.0]),
    ([-10, 7, 300, 11], [1.0, 0.5, 1.0]), ([-32768, 32767], [-1.0, 10.0]),
    ([1, 1, 1], [Float32.ofBits 0x7f800000, Float32.ofBits 0xff800000, Float32.ofBits 0x7fc00001])]
  checkReport "sum_levels" compiled mode config test report

/-- Both a literal and a bound word must force unsigned arithmetic on ILP32 and LLP64. -/
private def wideProduct (C : CdeTop) : C.Proc [.base .u32] .u32 :=
  C.argBase "flag" fun flag =>
    let m := C.u32 0xffffffff
    let chosen := C.cond (C.equal flag (C.u32 0)) m (C.u32 0xfffffffe)
    C.procBody <| C.letL (C.mul (C.cast .u32 m) m) fun square =>
      C.letL m fun factor => C.ret (C.add square (C.mul chosen factor))

example : ((Semantics.runProc "wide_product" wideProduct).map (fun f => (f 0, f 1))) =
    .ok (.ok 2, .ok 3) := by rfl'

private def checkWideProduct (directory : System.FilePath) (mode : NativeCall.CompilerMode) : IO Nat := do
  let proc := wideProduct LLVMCde.top
  let compiled ← NativeCall.compileProc directory mode "wide_product" proc
  unless (← compiled.invokeMany #[0, 1]) == #[2, 3] do
    throw (IO.userError s!"Incorrect UInt32 product ({mode.name})")
  if mode.name == "O2" then
    let clang ← NativeCall.clang
    let program ← IO.ofExcept (LLVMCde.compileModule (LLVMCde.top.define "wide_product" proc))
    for (target, width) in [("i386-unknown-none", LLVM.SizeWidth.w32), ("x86_64-pc-windows-msvc", .w64)] do
      let source ← LLVM.Program.toLLVM program ⟨width, target⟩
      let output ← IO.Process.output {cmd := clang, args := #["-target", target,
        "-S", "-x", "ir", "-", "-o", "-"]} (some source)
      unless output.exitCode == 0 do throw (IO.userError s!"{target}: {output.stderr}")
  return 2

def checkScalars (directory : System.FilePath) (mode : NativeCall.CompilerMode)
    (config : Configuration) : IO Nat := do
  let generated ← WordPrograms.check directory mode config
  let mut count := generated + (← checkMixed directory mode config) + (← checkWideProduct directory mode)
  for run in #[checkFamily directory mode config .u8,
      checkFamily directory mode config .u16, checkFamily directory mode config .u32,
      checkFamily directory mode config .u64, checkFamily directory mode config .i8,
      checkFamily directory mode config .i16, checkFamily directory mode config .i32,
      checkFamily directory mode config .i64, checkFamily directory mode config .f32,
      checkFamily directory mode config .f64] do
    count := count + (← run)
  return count

end LeanGenTests
