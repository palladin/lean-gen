import LeanGen.Testing.NativeCall
import LeanGen.Testing.Differential
import LeanGenTests.Basic
import LeanGenTests.Fixtures.SumOfSquares.Spec

set_option autoImplicit false

namespace LeanGenTests

open LeanGen LeanGen.Testing
open NativeCall (ArrayArgs Compiled)
open scoped LeanGen.Cde

def checkReport {Input Output Args Result : Type} [Repr Input] [Repr Output]
    (name : String) (compiled : Compiled Args Result)
    (runner : NativeCall.Runner) (config : Configuration)
    (test : Differential Input Output Args Result)
    (report : Report Input Output) : IO Nat := do
  if let some failure := report.failure then
    let request := compiled.executable.withFileName "failure.txt"
    #[failure.input |> test.adapter.lower] |> compiled.encodeRequest |> IO.FS.writeFile request
    IO.FS.writeFile (compiled.executable.withFileName "failure-details.txt")
      s!"kernel={name}, seed={config.seed}, samples={config.numTests}, runner={runner.name}\n{repr failure}\n"
    throw (IO.userError (s!"{name} disagrees with the Lean spec after {report.shrinks} shrinks" ++
      s!"\n{repr failure}\nExecutable: {compiled.executable}\nRequest: {request}"))
  return report.checked

/-- Reap the child even when a kernel takes the divergent path. -/
def exitWithin (executable request : System.FilePath) (timeoutMs : Nat) : IO (Option UInt32) := do
  let child ← IO.Process.spawn {
    cmd := executable.toString, args := #[request.toString]
    stdin := .null, stdout := .null, stderr := .inherit }
  let poll : IO (Option UInt32) := do
    let deadline := (← IO.monoMsNow) + timeoutMs
    repeat
      if let some rc ← child.tryWait then return some rc
      let now ← IO.monoMsNow
      if now >= deadline then return none
      IO.sleep (min 10 (deadline - now)).toUInt32
  let (status, _) ← tryFinally' poll fun result => do
    -- tryWait reaps a child as soon as it reports its exit code.
    if result.join.isNone then
      child.kill
      discard child.wait
  return status

/-- Run a single invalid request and verify that the generated bounds check aborts. -/
def checkRejected {Args Result : Type} (compiled : Compiled Args Result)
    (name : String) (args : Args) : IO Unit := do
  let request := compiled.executable.withFileName s!"reject-{name}.txt"
  IO.FS.writeFile request (compiled.encodeRequest #[args])
  let some rc ← exitWithin compiled.executable request 5000
    | throw <| IO.userError s!"{name} timed out before the expected bounds fault: {request}"
  let aborted := if System.Platform.isWindows then 3 else 134
  unless rc == aborted do
    throw <| IO.userError s!"{name}: expected SIGABRT, received exit {rc}: {request}"
  IO.FS.removeFile request

private def count (C : Cde) {size} (input : C.Exp .empty (.array size .u32)) : C.Stm .empty .u32 :=
  C.withAccumulator (C.u32 0) fun acc =>
    C.forArray (C.weaken input) fun _ => C.addAssign acc (C.u32 1)

private def writeOnly (C : Cde) : C.Stm .empty .u32 :=
  C.withLocal (C.u32 0) fun x => C.seq (C.assign x (C.u32 7)) (C.ret (C.u32 42))

private def lastIteration (C : Cde) (hi : Nat) (fits : hi < USize.size) : C.Stm .empty .u32 :=
  let lo := C.index (hi - 1) (Nat.lt_of_le_of_lt (Nat.sub_le hi 1) fits)
  C.withAccumulator (C.u32 0) fun acc =>
    C.for_ lo (C.index hi fits) fun _ => C.addAssign acc (C.u32 1)

/-- Comparisons, remainder and bound locals must observe wrapped UInt32 values. -/
private def wordArithmetic (C : Cde) : C.Stm .empty .u32 :=
  cde {
    let mut x : .u32 := 0xffffffff
    let mut passed : .u32 := 0
    if x + 1 == 0 then passed += 1
    if (x + 2) % 3 == 1 then passed += 2
    let square := x * x
    if square == 1 then passed += 4
    if x - (x - 3) == 3 then passed += 8
    x := x * (x + 2)
    if x == 0xffffffff then passed += 16
    if (x + 2) * (x + 3) == 2 then passed += 32
    return passed
  }

/-- The loop keeps its original bound when its body changes the source local. -/
private def boundSnapshot (C : Cde) {size} (input : C.Exp .empty (.array size .u32)) : C.Stm .empty .u32 :=
  cde {
    let mut upper : .index := C.arrayLen input
    let mut count : .u32 := 0
    for _ in [:upper] do
      upper := 0
      count += 1
    return count
  }

/-- Exercise index arithmetic at the target's largest index with a small input. -/
private def indexBoundaries (C : Cde) (limit : Fin USize.size) {size} (input : C.Exp .empty (.array size .u32)) : C.Stm .empty .u32 :=
  C.withAccumulator (C.u32 0) fun passed =>
    let largest := C.index limit.val limit.isLt
    let n := C.arrayLen (C.weaken input)
    let zero := C.index 0
    let check := fun x y => C.if_ (C.indexEq x y) (C.addAssign passed (C.u32 1)) C.unit
    C.seq (check (C.indexProductUpTo largest n largest) largest) <|
    C.seq (check (C.indexProductUpTo largest zero largest) zero) <|
    C.seq (check (C.indexNext largest largest) largest) <|
    C.seq (check (C.indexNext largest zero) zero) <|
    C.seq (check (C.indexSpan n n n) zero) <|
    C.seq (check (C.indexMulAdd largest zero largest largest) largest) <|
    C.seq (check (C.sizeOps.add largest n largest .clamp) largest) <|
    C.seq (check (C.indexDiv n zero) zero) (check (C.indexMod n zero) n)

/-- Force each checked expression, including operands of zero quotients and products. -/
private def rejectedSizes (C : Cde) (limit : Fin USize.size) : Array (String × C.Stm .empty .u32) :=
  let zero := C.index (σ := .empty) 0
  let one := C.index 1
  let largest := C.index limit.val limit.isLt
  let invalid := C.indexBound zero zero
  let invalidWord := C.sizeOps.toUInt64 invalid
  let force (e : C.Exp .empty .index) := C.letL e fun _ => C.ret (C.u32 7)
  #[("checked_dividend", force (C.indexDiv invalid zero)),
    ("checked_product_limit", force (C.indexProductUpTo zero zero invalid)),
    ("checked_self_comparison", force (C.cond (C.indexEq invalid invalid) zero zero)),
    ("checked_scalar_self_comparison",
      C.ret (C.cond (C.equal invalidWord invalidWord) (C.u32 1) (C.u32 0))),
    ("size_add_overflow", force (C.sizeOps.add largest one largest)),
    ("size_mul_overflow", force (C.sizeOps.mul largest (C.index 2) largest)),
    ("offset_overflow", force (C.indexMulAdd largest one one largest)),
    ("span_overrun", force (C.indexSpan zero one zero))]

private def requests (directory : System.FilePath) : IO (Array System.FilePath) := do
  return (← directory.readDir) |>.filterMap fun entry =>
    if entry.fileName |>.startsWith "call-" then some entry.path else none

/-- Two concurrent failed calls must each report an executable and an exact, replayable request. -/
private def checkReplay (compiled : Compiled (ArrayArgs UInt32) UInt32) : IO Unit := do
  let some directory := compiled.executable.parent | throw (IO.userError "Missing run directory")
  unless (← requests directory) |>.isEmpty do
    throw (IO.userError "Successful kernel calls left request files behind")
  let batches : Array (Array (ArrayArgs UInt32)) := #[#[.ofList 0 [2, 3], .ofList 99 []], #[.ofList 99 [17]]]
  let calls ← batches |>.mapM fun batch => batch |> compiled.invokeMany |> IO.asTask
  let outcomes ← calls |>.mapM (m := BaseIO) IO.wait
  let files ← requests directory
  unless files.size == batches.size do
    throw (IO.userError s!"Expected {batches.size} retained requests, found {files.size}")
  for (batch, outcome) in batches |>.zip outcomes do
    let .error err := outcome | throw (IO.userError "Runner accepted an unknown kernel selector")
    let message := toString err
    let some file := files.find? (fun path => message.contains path.toString)
      | throw (IO.userError s!"Missing replay path in diagnostic: {err}")
    unless message.contains compiled.executable.toString && message.contains "exit 4" &&
        (← IO.FS.readFile file) == compiled.encodeRequest batch do
      throw (IO.userError s!"Failed kernel call reported the wrong replay: {err}")
    let replay ← IO.Process.output { cmd := compiled.executable.toString, args := #[file.toString] }
    unless replay.exitCode == 4 do
      throw (IO.userError s!"Replaying {file} returned exit {replay.exitCode}")
  -- Both failures were deliberate. Remove their requests after verifying the diagnostic.
  files.forM IO.FS.removeFile

/-- Recompile with the same runner in the same directory, then exercise both handles. -/
def checkNativeCall (directory : System.FilePath) (runner : NativeCall.Runner)
    (squares : Compiled (ArrayArgs UInt32) UInt32) : IO Unit := do
  let C := runner.compiler.backend
  let xs : List UInt32 := [2, 3]
  let limit := runner.maxIndex
  let high := lastIteration C (limit.val / 2 + 1) (by
    have := limit.isLt
    have := USize.le_size
    omega)
  let last := lastIteration C limit.val limit.isLt
  let cases : Array (String × (runner.compiler.ArrayArg 0 .u32 → C.Stm .empty .u32) × UInt32) := #[
    ("sum_u32", fun input => C.withAccumulator (C.u32 0) fun acc =>
      C.forArray (C.weaken input) (C.addAssign acc), xs.sum),
    ("count", count C, UInt32.ofNat xs.length),
    ("constant", fun _ => C.ret (C.u32 42), 42), ("write_only", fun _ => writeOnly C, 42),
    ("unused_local", fun _ => Tests.weakened C, 3), ("snapshot", fun _ => Tests.snapshot C, 3),
    ("nested", fun _ => Tests.nested C, 10), ("high_bit", fun _ => high, 1), ("max_index", fun _ => last, 1),
    ("index_boundaries", indexBoundaries C limit, 9), ("word_arithmetic", fun _ => wordArithmetic C, 63),
    ("bound_snapshot", boundSnapshot C, UInt32.ofNat xs.length)]
  let rejected := (rejectedSizes C limit).map fun (name, body) => (name, fun _ : runner.compiler.ArrayArg 0 .u32 => body)
  let kernels := cases |>.map fun (name, body, _) => (name, body)
  let fixtures ← NativeCall.compileArray directory runner .u32 .u32 (kernels ++ rejected)
  let args := ArrayArgs.ofList 0 xs
  let first ← #[args] |> squares.invokeMany |> IO.asTask
  let actual ← Array.range cases.size
    |>.map (fun kernel => { args with kernel })
    |> fixtures.invokeMany
  for ((name, _, expected), value) in cases |>.zip actual do
    unless value == expected do
      throw (IO.userError s!"{name} ({runner.name}) returned {value}, expected {expected}")
  for ((name, _), i) in rejected.zipIdx do
    checkRejected fixtures name (.ofList (cases.size + i) [])
  for (name, body) in rejectedSizes Semantics.backend limit do
    let .error .outOfBounds := Semantics.execute (t := .u32) body
      | throw (IO.userError s!"{name}: expected a bounds fault in Lean")
  let original ← (← IO.wait first) |> IO.ofExcept
  unless original == #[Fixtures.SumOfSquares.Spec.sumOfSquares xs] &&
      squares.executable != fixtures.executable do
    throw (IO.userError "The earlier sum-of-squares handle changed after recompilation")
  checkReplay fixtures

end LeanGenTests
