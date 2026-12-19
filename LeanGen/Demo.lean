import LeanGen.VerifiedCCde.Examples
import LeanGen.VerifiedCCde.Viewer

/-! Generate GNU assembly for the verified compiler's x86-64 Linux target on any host. -/

set_option autoImplicit false

open LeanGen.VerifiedCCde in
def main (args : List String) : IO Unit := do
  let (suite, paths) := match args with
    | "--examples" :: name :: rest => (name, rest)
    | _ => ("benchmarks", args)
  let dir : System.FilePath ← match paths with
    | [] => pure "build/example"
    | [path] => pure path
    | _ => throw (IO.userError "Usage: lean-gen-demo [--examples benchmarks|sdr|rle|mandelbrot|viewer] [directory]")
  let unit ← IO.ofExcept (if suite == "viewer" then viewer else examples suite)
  let asm ← IO.ofExcept unit.assembly
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / "kernel.s") asm
  IO.println s!"Wrote {dir / "kernel.s"} for x86-64 Linux"
