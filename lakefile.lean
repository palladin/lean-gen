import Lake
open Lake DSL

package «lean-gen» where
  version := v!"0.1.0"
  testDriver := "leanGenTest"

require plausible from git "https://github.com/leanprover-community/plausible"
  @ "054b228ce0ac61d767c6e71ba73a24728f191b72"

require Kraken from git "https://github.com/AeneasVerif/kraken"
  @ "20c0659c277f62439d9f5f1573894038138bdf46"

@[default_target] lean_lib LeanGen

lean_lib LeanGenRunner

-- The two Kraken ISA libraries cannot be imported into one Lean environment.
@[default_target] lean_lib LeanGenX64

@[default_target] lean_exe «lean-gen-x64» where
  root := `LeanGenX64.Main

@[default_target] lean_lib LeanGenTests

@[default_target] lean_exe «lean-gen-demo» where
  root := `Main
  -- The Mandelbrot preview uses the same native adapter as the differential tests.
  needs := #[`@/«lean-gen-x64», `+LeanGenRunner:o, `+LeanGen.Kraken.Runtime:o, `+LeanGen.Cde.Scalar:o]

-- Generate for the host once and link the actual Kraken entry point into the live viewer.
target mandelbrotKernel pkg : System.FilePath := do
  let some demo := pkg.findLeanExe? `«lean-gen-demo» | error "Missing lean-gen-demo"
  let dir := pkg.irDir / "mandelbrot"
  let asm ← buildFileAfterDep (dir / "viewer.s") (← demo.fetch) (text := true) fun exe =>
    proc (quiet := true) {
      cmd := exe.toString, args := #["--examples", "mandelbrot", "--viewer", dir.toString] }
  buildO (dir / "viewer.o") asm

@[default_target] lean_exe mandelbrot where
  root := `LeanGen.Examples.Mandelbrot.Viewer.Live
  moreLinkObjs := #[mandelbrotKernel]

@[default_target] lean_exe leanGenTest where
  root := `LeanGenTests.Main
  moreLinkObjs := #[mandelbrotKernel]
  supportInterpreter := true
  -- Check the x86-64 proofs separately from the AArch64 test executable.
  needs := #[`@/«lean-gen-x64», `+LeanGenTests.X64:olean,
    `+LeanGenRunner:o, `+LeanGen.Kraken.Runtime:o, `+LeanGen.Cde.Scalar:o]
