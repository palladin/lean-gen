import LeanGen.Examples

set_option autoImplicit false

def main (args : List String) : IO Unit := do
  let (target, paths) ← match args with
    | "--target" :: arch :: paths => pure (← IO.ofExcept (LeanGen.NativeTarget.parse arch), paths)
    | _ => pure (← IO.ofExcept LeanGen.NativeTarget.host, args)
  let (suite, paths) := match paths with
    | "--examples" :: name :: rest => (name, rest)
    | _ => ("benchmarks", paths)
  unless paths.length ≤ 1 && !paths.any (·.startsWith "--") do
    throw <| IO.userError "Usage: lean-gen-demo [--target aarch64|x86_64] [--examples benchmarks|rle|sdr] [directory]"
  let program ← IO.ofExcept <| match suite with
    | "benchmarks" => LeanGen.Examples.compileModule target.compiler
    | "rle" => LeanGen.Examples.Strymonas.RunLengthEncoding.compileModule target.compiler
    | "sdr" => LeanGen.Examples.SDR.compileModule target.compiler
    | _ => .error s!"Unknown example collection '{suite}'. Choose benchmarks, rle or sdr."
  let directory : System.FilePath := paths.headD "build/example"
  IO.FS.createDirAll directory
  let path := directory / "kernel.s"
  target.writeAssembly program path
  IO.println s!"Generated {path} for {target}"
