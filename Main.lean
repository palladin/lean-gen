import LeanGen

/-! Emit the example kernel. Property testing lives in LeanGenTests.Main. -/

set_option autoImplicit false

def main (args : List String) : IO Unit := do
  let directory : System.FilePath := args.headD "build/example"
  IO.FS.createDirAll directory
  let source := LeanGen.CCde.preamble ++ LeanGen.CCde.render "sum_squares"
    (LeanGen.Example.kernel LeanGen.CCde.backend { data := "input", size := "n" })
  let path := directory / "kernel.c"
  IO.FS.writeFile path source
  IO.println s!"Generated {path}"
