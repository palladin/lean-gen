import LeanGen.Examples

set_option autoImplicit false

def main (args : List String) : IO Unit := do
  let directory : System.FilePath := args.headD "build/example"
  IO.FS.createDirAll directory
  let program ← IO.ofExcept LeanGen.Examples.compileModule
  let path := directory / "kernel.s"
  program.writeAssembly path
  IO.println s!"Generated {path}"
