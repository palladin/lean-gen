import LeanGen.LLVM.Emit

/-! Command-line entry point for the side-by-side LLVM toolchain. -/

def main (args : List String) : IO Unit := do
  let [input, output, format] := args | throw (IO.userError "Expected request, output and format")
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile input))
  let request : LeanGen.LLVM.Request.Module ← IO.ofExcept (Lean.fromJson? json)
  request.write output format
