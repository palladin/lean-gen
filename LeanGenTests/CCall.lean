import LeanGen.Testing.CCall
import LeanGenTests.Basic

set_option autoImplicit false

namespace LeanGenTests

open LeanGen LeanGen.Testing

private def sum (B : Cde) (input : B.Arr UInt32) : B.Stm Unit UInt32 :=
  B.withAccumulator (B.u32 0) fun acc =>
    B.forArray input fun x => B.addAssign acc x

private def count (B : Cde) (input : B.Arr UInt32) : B.Stm Unit UInt32 :=
  B.withAccumulator (B.u32 0) fun acc =>
    B.forArray input fun _ => B.addAssign acc (B.u32 1)

private def writeOnly (B : Cde) : B.Stm Unit UInt32 :=
  B.newRef (B.u32 0) fun x => B.seq (B.assign x (B.u32 7)) (B.ret (B.u32 42))

private def lastIteration (B : Cde) (hi : Nat) (fits : hi < USize.size) : B.Stm Unit UInt32 :=
  let lo := B.index (hi - 1) (Nat.lt_of_le_of_lt (Nat.sub_le hi 1) fits)
  B.withAccumulator (B.u32 0) fun acc =>
    B.for_ lo (B.index hi fits) fun _ => B.addAssign acc (B.u32 1)

private def requests (directory : System.FilePath) : IO (Array System.FilePath) := do
  return (← directory.readDir).filterMap fun entry =>
    if entry.fileName.startsWith "call-" then some entry.path else none

/-- Two concurrent failed calls must each report an executable and an exact, replayable request. -/
private def checkReplay (compiled : CCall.Compiled) : IO Unit := do
  let some directory := compiled.executable.parent | throw (IO.userError "Missing run directory")
  unless (← requests directory).isEmpty do
    throw (IO.userError "Successful C calls left request files behind")
  let batches := #[#[CCall.U32ArrayArgs.ofList 0 [2, 3], .ofList 99 []], #[.ofList 99 [17]]]
  let calls ← batches.mapM fun batch => IO.asTask (compiled.invokeMany batch)
  let outcomes ← calls.mapM (m := BaseIO) IO.wait
  let files ← requests directory
  unless files.size == batches.size do
    throw (IO.userError s!"Expected {batches.size} retained requests, found {files.size}")
  for (batch, outcome) in batches.zip outcomes do
    let .error err := outcome | throw (IO.userError "C accepted an unknown kernel selector")
    let message := toString err
    let some file := files.find? (fun path => message.contains path.toString)
      | throw (IO.userError s!"Missing replay path in diagnostic: {err}")
    unless message.contains compiled.executable.toString && message.contains "exit 4" &&
        (← IO.FS.readFile file) == CCall.encode batch do
      throw (IO.userError s!"Failed C call reported the wrong replay: {err}")
    let replay ← IO.Process.output { cmd := compiled.executable.toString, args := #[file.toString] }
    unless replay.exitCode == 4 do
      throw (IO.userError s!"Replaying {file} returned exit {replay.exitCode}")
  -- Both failures were deliberate. Remove their requests after verifying the diagnostic.
  files.forM IO.FS.removeFile

/-- Recompile in the same directory and mode, then exercise both handles. -/
def checkCCall (directory : System.FilePath) (mode : CCall.CompilerMode)
    (squares : CCall.Compiled) : IO Unit := do
  let C := CCde.backend
  let xs : List UInt32 := [2, 3]
  let high := lastIteration C (USize.size / 2) (Nat.div_lt_self USize.size_pos (by decide))
  let last := lastIteration C (USize.size - 1) (Nat.sub_lt USize.size_pos (by decide))
  let cases : Array (String × C.Stm Unit UInt32 × UInt32) := #[
    ("sum", sum C CCde.input, xs.sum), ("count", count C CCde.input, UInt32.ofNat xs.length),
    ("constant", C.ret (C.u32 42), 42), ("write_only", writeOnly C, 42),
    ("unused_local", Tests.weakened C, 3), ("snapshot", Tests.snapshot C, 3),
    ("nested", Tests.nested C, 10), ("high_bit", high, 1), ("max_index", last, 1)]
  let fixtures ← CCall.compile directory mode (cases.map fun (name, body, _) => (name, body))
  let args := CCall.U32ArrayArgs.ofList 0 xs
  let first ← IO.asTask (squares.invokeMany #[args])
  let actual ← fixtures.invokeMany ((Array.range cases.size).map fun kernel => { args with kernel })
  for ((name, _, expected), value) in cases.zip actual do
    unless value == expected do
      throw (IO.userError s!"{name} ({mode.name}) returned {value}, expected {expected}")
  let original ← IO.ofExcept (← IO.wait first)
  unless original == #[Example.spec xs] && squares.executable != fixtures.executable do
    throw (IO.userError "The earlier sum-of-squares handle changed after recompilation")
  checkReplay fixtures

end LeanGenTests
