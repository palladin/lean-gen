import LeanGen

/-! Emit the runnable kernels in one C translation unit. -/

set_option autoImplicit false

def main (args : List String) : IO Unit := do
  let directory : System.FilePath := args.headD "build/example"
  IO.FS.createDirAll directory
  let source ← IO.ofExcept LeanGen.Examples.renderModule
  let path := directory / "kernel.c"
  IO.FS.writeFile path source
  IO.println s!"Generated {path}"
