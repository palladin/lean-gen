import LeanGen.Examples

set_option autoImplicit false

def main (args : List String) : IO Unit := do
  let (target, paths) ← match args with
    | "--target" :: arch :: paths => pure (← IO.ofExcept (LeanGen.NativeTarget.parse arch), paths)
    | _ => pure (← IO.ofExcept LeanGen.NativeTarget.host, args)
  unless paths.length ≤ 1 && !paths.any (·.startsWith "--") do
    throw <| IO.userError "Usage: lean-gen-demo [--target aarch64|x86_64] [directory]"
  let directory : System.FilePath := paths.headD "build/example"
  IO.FS.createDirAll directory
  let program ← IO.ofExcept (LeanGen.Examples.compileModule target.compiler)
  let path := directory / "kernel.s"
  target.writeAssembly program path
  IO.println s!"Generated {path} for {target}"
