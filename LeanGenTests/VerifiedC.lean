import LeanGenTests.VerifiedC.Runner
import LeanGenTests.Effects
import LeanGen.VerifiedCCde.Viewer
import LeanGenTests.Fixtures.Memory.Spec
import LeanGenTests.Fixtures.SumOfSquares.Kernel
import LeanGen.Testing.Differential

/-! Generated C, verified compiler, native executable, independent Lean specifications. -/

set_option autoImplicit false

namespace LeanGenTests.VerifiedC
open LeanGen LeanGen.Testing LeanGen.Examples.Strymonas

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

abbrev Input := List Int32 × List Int32 × UInt32

private def expected (input : Input) : Array UInt64 := Id.run do
  let (xs, ys, seed) := input
  let mut out := #[Benchmarks.Spec.sumOfSquares xs, Benchmarks.Spec.sum xs,
    Benchmarks.Spec.sumOfSquaresEven xs] |>.map Int64.toUInt64
  for e in wordPairs do out := out.push (e.spec xs ys).toUInt64
  let norm := Fixtures.Memory.Spec.pointNorm xs.length.toUInt32 ys.length.toUInt32
  let (count, squares) := Fixtures.Memory.Spec.squareInPlace (xs.toArray.map Int32.toUInt32)
  out := (out.push norm.toUInt64).push count.toUInt64 ++ squares.map UInt32.toUInt64
  let bytes := squares.toList.map UInt32.toUInt8
  out := out.push (Benchmarks.Spec.decoding bytes (ys.map fun x => x.toUInt32.toUInt8)).toUInt64
  let (sum, printed) := Effects.Spec.runSeeded seed
  return out.push sum ++ printed.map UInt32.toUInt64

-- Use a printable, fixed-width encoding across process pipes, including zero and sign bits.
private def encode (xs : Array Input) : IO String := do
  let mut words := #[xs.size.toUInt64]
  for (left, right, seed) in xs do
    for input in [left, right] do
      unless input.length ≤ capacity do throw (IO.userError "Test input exceeds runner capacity")
      words := words.push input.length.toUInt64
      for x in input do words := words.push x.toUInt32.toUInt64
    words := words.push seed.toUInt64
  let mut data := ByteArray.emptyWithCapacity (16 * words.size)
  for v in words do
    for i in [0:16] do
      data := data.push (65 + ((v >>> (4 * (15 - i)).toUInt64) &&& 15).toUInt8)
  return String.fromUTF8! data

private def decode (xs : Array Input) (s : String) : IO (Array (Array UInt64)) := do
  let data := s.toUTF8
  let mut off := 0
  let mut results := #[]
  for (left, _) in xs do
    let mut row := #[]
    -- The effect kernel returns a sum followed by two ordered print events.
    for _ in [0:3 + wordPairs.size + 3 + left.length + 3] do
      let mut v : UInt64 := 0
      for i in [0:16] do
        let some c := data[off]? | throw (IO.userError "Truncated native result")
        unless 65 ≤ c && c ≤ 80 do throw (IO.userError "Invalid native result")
        v := v ||| ((c - 65).toUInt64 <<< (4 * i).toUInt64)
        off := off + 1
      row := row.push v
    results := results.push row
  unless off == data.size do throw (IO.userError "Trailing bytes in native result")
  return results

private def native (cmd : IO.Process.SpawnArgs) (config : Configuration) : IO Unit := do
  let test : Differential Input (Array UInt64) Input (Array UInt64) := {
    spec := expected
    adapter := ⟨id, Except.ok⟩
    invokeMany := fun xs => do decode xs (← IO.Process.run cmd (some (← encode xs))) }
  let _ : Plausible.Arbitrary Input := ⟨do return (← inputGenerator, ← inputGenerator, ← word)⟩
  let seeds := Effects.boundarySeeds
  let fixed := boundaryInputs.mapIdx fun i xs =>
    (xs, boundaryInputs[boundaryInputs.size - 1 - i]!, seeds[i % seeds.size]!)
  let result ← test.run config (fixed ++ #[([], [], 0), ([1, 2, 3], [4, 5, 6], 42)])
  if let some failure := result.failure then
    throw (IO.userError s!"Native mismatch after {result.shrinks} shrinks: {repr failure}")
  IO.println s!"x86-64 Linux: {result.checked} cases passed all 11 benchmarks, record, in-place and effects checks"

private def emit (dir : System.FilePath) (name : String) (p : Except String VerifiedCCde.Checked) :
    IO System.FilePath := do
  let assembly ← IO.ofExcept (p >>= VerifiedCCde.Checked.assembly)
  let path := dir / (name ++ ".s")
  IO.FS.writeFile path assembly
  return path

def run (config : Configuration) : IO Unit := do
  let dir : System.FilePath := "build/verified-c"
  IO.FS.createDirAll dir
  let mut paths := #[]
  for suite in ["benchmarks", "rle", "sdr", "mandelbrot"] do
    paths := paths.push (← emit dir suite (VerifiedCCde.examples suite))
  paths := paths.push (← emit dir "viewer" VerifiedCCde.viewer)
  paths := paths.push (← emit dir "module" (VerifiedCCde.compileModule
    (Fixtures.Procedures.procedures VerifiedCCde.top)))
  paths := paths.push (← emit dir "mutable" (VerifiedCCde.compileMutArray
    "square_in_place" Fixtures.Memory.Kernel.squareInPlace))
  paths := paths.push (← emit dir "particle" (VerifiedCCde.compileKernel
    "particle_moment" Fixtures.Memory.Kernel.particleMomentProc))
  paths := paths.push (← emit dir "squares" (VerifiedCCde.compileKernel
    "sum_squares" Fixtures.SumOfSquares.Kernel.sumOfSquaresProc))
  let runner ← emit dir "runner" testProgram
  let nativeHost := System.Platform.isLinux && System.Platform.target.startsWith "x86_64"
  unless nativeHost do
    let generator := (← IO.appDir) / "generateNativeTests"
    discard <| IO.Process.run {cmd := generator.toString, args := #[(dir / "fixtures.s").toString]}
  IO.println "Verified C intake and x86-64 code generation passed for all collections and fixtures"
  if nativeHost then
    for path in paths do
      discard <| IO.Process.run {cmd := "cc", args := #["-c", path.toString, "-o", (path.withExtension "o").toString]}
    let exe := (dir / "runner").toString
    discard <| IO.Process.run {cmd := "cc", args := #[runner.toString, "-o", exe]}
    native {cmd := exe} config
    let fixtures := (← IO.appDir) / "nativeFixtures"
    IO.print (← IO.Process.run {cmd := fixtures.toString})
  else if (← IO.getEnv "LEAN_GEN_TEST_DOCKER") == some "1" then
    IO.println "Docker runs the integer batch. The Lean runtime fixtures require x86-64 Linux."
    let path ← IO.FS.realPath runner
    native {cmd := "docker", args := #["run", "--rm", "-i", "--network=none",
      "--platform=linux/amd64", "--mount", s!"type=bind,src={path},dst=/runner.s,readonly",
      "gcc:14-bookworm", "sh", "-ec", "cc /runner.s -o /tmp/runner && exec /tmp/runner"]} config
  else
    IO.println "Native execution skipped on this host. Run on x86-64 Linux for the complete suite."

end LeanGenTests.VerifiedC

def main (args : List String) : IO Unit := do
  let cfg : LeanGen.Testing.Configuration ← match args.map String.toNat? with
    | [] => pure {}
    | [some seed] => pure { seed }
    | [some seed, some numTests] => pure { seed, numTests }
    | _ => throw (IO.userError "Usage: lake test -- [seed [samples-per-kernel]]")
  LeanGenTests.VerifiedC.run cfg
