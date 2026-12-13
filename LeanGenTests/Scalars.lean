import LeanGenTests.WordPrograms
import LeanGenTests.Fixtures.MixedScalars.Correctness
import LeanGenTests.Fixtures.SumOfSquares.Kernel
import LeanGenTests.Fixtures.SumOfSquares.Spec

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

def scalarGen (k : Cde.Scalar) : Plausible.Gen k.denote := do
  let choice ← Plausible.Gen.choose Nat 0 2 (by decide)
  if choice.val == 0 then
    return ← Plausible.Gen.elements (edges k) (by simp [edges])
  let bits ← Plausible.Gen.choose Nat 0 (2 ^ k.width - 1) (Nat.zero_le _)
  return k.ofBits bits.val

abbrev shrinkScalar (k : Cde.Scalar) : Plausible.Shrinkable k.denote :=
  ⟨fun x => Plausible.Shrinkable.shrink (k.toBits x) |>.map k.ofBits⟩

/-- Arithmetic can produce different NaN payloads. Every other bit is observable,
including the sign of a floating-point zero. Transport tests also observe NaN payloads. -/
def observe (k : Cde.Scalar) : k.denote → Nat :=
  match k with
  | .int i => (Cde.Scalar.int i).toBits
  | .f32 => fun x => if x.isNaN then 0x7fc00000 else x.toBits.toNat
  | .f64 => fun x => if x.isNaN then 0x7ff8000000000000 else x.toBits.toNat

private def lastValue {k : Cde.Scalar} (C : Cde) {n}
    (input : C.Exp .empty (.array n (.scalar k))) : C.Stm .empty (.scalar k) :=
  cde {
    let mut last : .scalar k := 0
    for x in input do last := x
    return last
  }

private def selfCompare {k : Cde.Scalar} (C : Cde) {n}
    (input : C.Exp .empty (.array n (.scalar k))) : C.Stm .empty (.scalar k) :=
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
    (input : C.Exp .empty (.array n (.scalar k))) : C.Stm .empty (.scalar k) :=
  cde {
    let mut acc : .scalar k := 0
    for x in input do
      if x < acc then acc := acc - x
      else if x == acc then acc := -x
      else acc += x * x
    return acc
  }

private def divide {k : Cde.Scalar} (C : Cde) {n}
    (input : C.Exp .empty (.array n (.scalar k))) : C.Stm .empty (.scalar k) :=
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
    (input : C.Exp .empty (.array n (.scalar k))) : C.Stm .empty (.scalar k) :=
  cde {
    let mut result : .scalar k := 0
    for x in input do result := (1 + x) * (1 - x) - 1
    return result
  }

private def convertLast (src dst : Cde.Scalar)
    (C : Cde) {n} (input : C.Exp .empty (.array n (.scalar src))) : C.Stm .empty (.scalar dst) :=
  cde {
    let mut last : .scalar dst := C.lit (dst.ofBits 0)
    for x in input do last := C.cast dst x
    return last
  }

/-- The kernel result retains the destination type, so narrowing the result again cannot hide
an incorrect cast. Each input/output type pair has its own native ABI signature. -/
private def checkConversion (directory : System.FilePath) (runner : NativeCall.Runner)
    (config : Configuration) (src dst : Cde.Scalar) [Plausible.Arbitrary (List src.denote)]
    [Plausible.Shrinkable src.denote] [Repr src.denote] (fixed : Array (List src.denote)) : IO Nat := do
  let kindName : Cde.Scalar → String
    | .int k => (if k.isSigned then "i" else "u") ++ toString k.width
    | .f32 => "f32"
    | .f64 => "f64"
  let name := s!"cast_{kindName src}_to_{kindName dst}"
  let compiled ← NativeCall.compileArray directory runner src dst #[(name, convertLast src dst runner.compiler.backend)]
  let test : Differential (List src.denote) Nat (NativeCall.ArrayArgs src.denote) dst.denote := {
    spec := fun xs => xs.getLast? |>.map (src.convert dst) |>.getD (dst.ofBits 0) |> observe dst
    adapter := ⟨NativeCall.ArrayArgs.ofList 0, Except.ok ∘ observe dst⟩
    invokeMany := compiled.invokeMany }
  let report ← test.run config fixed
  checkReport name compiled runner config test report

private def targets : List Cde.Scalar :=
  [.u8, .u16, .u32, .u64, .i8, .i16, .i32, .i64, .f32, .f64]

private structure Case (g : Native.Generator) (k : Cde.Scalar) where
  name : String
  kernel : g.ArrayArg 0 (.scalar k) → g.backend.Stm .empty (.scalar k)
  spec : List k.denote → k.denote
  bits : k.denote → Nat

/-- Use the first two cells, padding short inputs with zero. Bind each source
value once so the cases exercise register and stack operands as well as literals. -/
private def binaryCase (g : Native.Generator) (k : Cde.Scalar) (name : String)
    (op : g.backend.Exp .empty (.scalar k) → g.backend.Exp .empty (.scalar k) →
      g.backend.Exp .empty (.scalar k))
    (spec : k.denote → k.denote → k.denote) : Case g k :=
  let C := g.backend
  { name
    kernel := fun xs =>
      let get := fun i => C.cond (C.indexLt i (C.arrayLen xs)) (C.getAtIndex xs i) (C.tbaseZero k)
      C.letL (get (C.index 0)) fun x =>
        C.letL (get (C.index 1)) fun y => C.ret (op x y)
    spec := fun xs => spec (xs[0]?.getD (k.ofNat 0)) (xs[1]?.getD (k.ofNat 0))
    bits := observe k }

private def integerCases (g : Native.Generator) (k : Cde.IntType)
    [Mod k.denote] [AndOp k.denote] [OrOp k.denote] [XorOp k.denote] [Complement k.denote]
    [ShiftLeft k.denote] [ShiftRight k.denote] [Min k.denote] [Max k.denote] :
    Array (Case g (.int k)) :=
  let C := g.backend
  let test := binaryCase g (.int k)
  #[test "integer_remainder" C.mod (· % ·),
    test "bit_and" C.logAnd (· &&& ·),
    test "bit_or" C.logOr (· ||| ·),
    test "bit_xor" C.logXor (· ^^^ ·),
    test "bit_not" (fun x _ => C.logNot x) (fun x _ => ~~~x),
    test "shift_left" C.shiftLeft (· <<< ·),
    test "shift_right" C.shiftRight (· >>> ·),
    test "minimum" C.imin min,
    test "maximum" C.imax max]

-- Independent platform oracles for the exact Lean significand calculation.
@[extern "fmodf"] private opaque fmod32 : Float32 → Float32 → Float32
@[extern "fmod"] private opaque fmod64 : Float → Float → Float

private def mathCases (g : Native.Generator) (k : Cde.Scalar) [Cde.IsFloat k]
    (sin cos exp log atan : k.denote → k.denote) (atan2 rem : k.denote → k.denote → k.denote) :
    Array (Case g k) :=
  let C := g.backend
  let test := binaryCase g k
  #[test "sine" (fun x _ => C.sin x) (fun x _ => sin x),
    test "cosine" (fun x _ => C.cos x) (fun x _ => cos x),
    test "exponential" (fun x _ => C.exp x) (fun x _ => exp x),
    test "logarithm" (fun x _ => C.log x) (fun x _ => log x),
    test "arctangent" (fun x _ => C.atan x) (fun x _ => atan x),
    test "angle" C.atan2 atan2,
    test "float_remainder" C.rem rem]

private def operationCases (g : Native.Generator) (k : Cde.Scalar) : Array (Case g k) :=
  match k with
  | .int .u8 | .int .u16 | .int .u32 | .int .u64
  | .int .i8 | .int .i16 | .int .i32 | .int .i64 => integerCases g _
  | .f32 => mathCases g .f32 Float32.sin Float32.cos Float32.exp Float32.log
      Float32.atan Float32.atan2 fmod32
  | .f64 => mathCases g .f64 Float.sin Float.cos Float.exp Float.log Float.atan Float.atan2 fmod64

private def checkFamily (directory : System.FilePath) (runner : NativeCall.Runner)
    (config : Configuration) (k : Cde.Scalar) [OfNat k.denote 0] [OfNat k.denote 1]
    [Neg k.denote] [Add k.denote] [Sub k.denote] [Mul k.denote] [Div k.denote]
    [BEq k.denote] [LT k.denote] [DecidableLT k.denote] [Repr k.denote] : IO Nat := do
  let _ : Plausible.Arbitrary (List k.denote) := ⟨Plausible.Gen.listOf (scalarGen k)⟩
  let _ : Plausible.Shrinkable k.denote := shrinkScalar k
  let C := runner.compiler.backend
  let cases : Array (Case runner.compiler k) := #[
    ⟨"identity_bits", lastValue C, (·.getLast?.getD 0), k.toBits⟩,
    ⟨"self_compare", selfCompare C, fun xs =>
      xs.getLast? |>.map (fun x => if x == x then 1 else 0) |>.getD 0, k.toBits⟩,
    ⟨"squares", Fixtures.SumOfSquares.Kernel.sumOfSquares C,
      Fixtures.SumOfSquares.Spec.sumOfSquares, observe k⟩,
    ⟨"arithmetic", arithmetic C, fun xs => xs |>.foldl (fun a x =>
      if x < a then a - x else if x == a then -x else a + x * x) 0, observe k⟩,
    ⟨"quotient", divide C, fun xs => xs.tail |>.foldl (· / ·) (xs.head?.getD 0), observe k⟩]
  let cases := if k.intType?.isSome then cases else cases.push
    ⟨"rounded_product", rounding C,
      fun xs => xs.getLast? |>.map (fun x => (1 + x) * (1 - x) - 1) |>.getD 0, observe k⟩
  let test := binaryCase runner.compiler k
  let firstBinary := cases.size
  let cases := cases ++ operationCases runner.compiler k ++ #[
    test "at_most" (fun x y => C.cond (C.le x y) (C.lit 1) (C.lit 0))
      (fun x y => if x < y || x == y then 1 else 0),
    test "at_least" (fun x y => C.cond (C.ge x y) (C.lit 1) (C.lit 0))
      (fun x y => if y < x || x == y then 1 else 0)]
  let sample := edges k
  let constants := sample.toArray.zipIdx |>.map fun (x, i) =>
    (s!"literal_{i}", fun _ : runner.compiler.ArrayArg 0 (.scalar k) => C.ret (C.lit x))
  let kernels := cases |>.map fun c => (c.name, c.kernel)
  let compiled ← NativeCall.compileArray directory runner k k (kernels ++ constants)
  let args := constants.zipIdx |>.map fun (_, i) => NativeCall.ArrayArgs.ofList (cases.size + i) []
  let results ← compiled.invokeMany args
  unless results.map k.toBits == (sample |>.map k.toBits |>.toArray) do
    let request := compiled.executable.withFileName "literal-failure.txt"
    IO.FS.writeFile request (compiled.encodeRequest args)
    throw (IO.userError s!"Scalar literal bit mismatch ({runner.name})\nExecutable: {compiled.executable}\nRequest: {request}")
  let min := k.ofBits (2 ^ (k.width - 1))
  let ones := k.ofBits (2 ^ k.width - 1)
  let fixed := #[[], sample, [min, ones], [min, k.ofBits 0]] ++
    (sample |>.map (fun x => [x]) |>.toArray)
  let counts := [0, 1, k.width - 1, k.width, k.width + 1, 63, 64, 65, 255]
  let pairs := if k.intType?.isSome then
      [min, ones, k.ofBits 1, k.ofBits 5, k.ofBits (2 ^ k.width - 7)] |>.flatMap fun x =>
        (counts.map fun n => [x, k.ofBits n]) ++ [[x, ones], [x, k.ofBits 3]]
    else
      sample.flatMap fun x => sample.map fun y => [x, y]
  let binaryInputs := fixed ++ pairs.toArray
  let mut count := constants.size
  for (c, i) in cases.zipIdx do
    let test : Differential (List k.denote) Nat (NativeCall.ArrayArgs k.denote) k.denote :=
      ⟨c.bits ∘ c.spec, ⟨NativeCall.ArrayArgs.ofList i, .ok ∘ c.bits⟩, compiled.invokeMany⟩
    let report ← test.run config (if i < firstBinary then fixed else binaryInputs)
    count := count + (← checkReport c.name compiled runner config test report)
  for dst in targets do
    count := count + (← checkConversion directory runner config k dst fixed)
  return count

private def checkMixed (directory : System.FilePath) (runner : NativeCall.Runner)
    (config : Configuration) : IO Nat := do
  let _ : Plausible.Arbitrary (List Int16 × List Float32) := ⟨do
    return (← Plausible.Gen.listOf (scalarGen .i16), ← Plausible.Gen.listOf (scalarGen .f32))⟩
  let _ : Plausible.Shrinkable Int16 := shrinkScalar .i16
  let _ : Plausible.Shrinkable Float32 := shrinkScalar .f32
  let compiled ← NativeCall.compileArrays directory runner .i16 .f32 .u64
    #[("sum_levels", Fixtures.MixedScalars.Kernel.sumLevels runner.compiler.backend)]
  let test : Differential (List Int16 × List Float32) UInt64 _ UInt64 := {
    spec := fun (samples, gains) => Fixtures.MixedScalars.Spec.sumLevels samples gains
    adapter := ⟨NativeCall.PairArgs.ofLists 0, .ok⟩
    invokeMany := compiled.invokeMany }
  let report ← test.run config #[([], []), ([1], []), ([], [1.0]),
    ([-10, 7, 300, 11], [1.0, 0.5, 1.0]), ([-32768, 32767], [-1.0, 10.0]),
    ([1, 1, 1], [Float32.ofBits 0x7f800000, Float32.ofBits 0xff800000, Float32.ofBits 0x7fc00001])]
  checkReport "sum_levels" compiled runner config test report

/-- Both a literal and a bound word must force unsigned arithmetic on ILP32 and LLP64. -/
private def wideProduct (C : CdeTop) : C.Proc [.base .u32] .u32 :=
  C.argBase "flag" fun flag =>
    let m := C.u32 0xffffffff
    let chosen := C.cond (C.equal flag (C.u32 0)) m (C.u32 0xfffffffe)
    C.procBody <| C.letL (C.mul (C.cast .u32 m) m) fun square =>
      C.letL m fun factor => C.ret (C.add square (C.mul chosen factor))

example : ((Semantics.runProc "wide_product" wideProduct).map (fun f => (f 0, f 1))) =
    .ok (.ok 2, .ok 3) := by rfl'

private def checkWideProduct (directory : System.FilePath) (runner : NativeCall.Runner) : IO Nat := do
  let proc := wideProduct runner.compiler.top
  let compiled ← NativeCall.compileProc directory runner "wide_product" proc
  unless (← compiled.invokeMany #[0, 1]) == #[2, 3] do
    throw (IO.userError s!"Incorrect UInt32 product ({runner.name})")
  return 2

private def localArithmetic (C : CdeTop) : C.Proc [.base .i32] .i32 :=
  C.argBase "input" fun input => C.procBody <| cde {
    let mut x := input
    x += 1
    return x - 4095
  }

private def checkLocalArithmetic (directory : System.FilePath) (runner : NativeCall.Runner) : IO Nat := do
  let inputs : Array Int32 := #[Int32.minValue, -1, 0, 4094, Int32.maxValue]
  let proc := localArithmetic runner.compiler.top
  let compiled ← NativeCall.compileProc directory runner "local_arithmetic" proc
  unless (← compiled.invokeMany inputs) == inputs.map (fun x => x + 1 - 4095) do
    throw (IO.userError s!"Incorrect Int32 local arithmetic ({runner.name})")
  return inputs.size

def checkScalars (directory : System.FilePath) (runner : NativeCall.Runner)
    (config : Configuration) : IO Nat := do
  let generated ← WordPrograms.check directory runner config
  let mut count := generated + (← checkMixed directory runner config) + (← checkWideProduct directory runner)
  for run in #[checkLocalArithmetic directory runner,
      checkFamily directory runner config .u8,
      checkFamily directory runner config .u16, checkFamily directory runner config .u32,
      checkFamily directory runner config .u64, checkFamily directory runner config .i8,
      checkFamily directory runner config .i16, checkFamily directory runner config .i32,
      checkFamily directory runner config .i64, checkFamily directory runner config .f32,
      checkFamily directory runner config .f64] do
    count := count + (← run)
  return count

end LeanGenTests
