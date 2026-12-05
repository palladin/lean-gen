import LeanGen

/-! Emit the runnable Strymonas kernels in one C translation unit. -/

set_option autoImplicit false

def main (args : List String) : IO Unit := do
  let directory : System.FilePath := args.headD "build/example"
  IO.FS.createDirAll directory
  let functions := LeanGen.Examples.Strymonas.kernels
    |>.toList
    |>.map (fun (name, body) => LeanGen.CCde.render name body)
    |> String.intercalate "\n"
  let path := directory / "kernel.c"
  IO.FS.writeFile path (LeanGen.CCde.preamble ++ functions)
  IO.println s!"Generated {path}"
