import LeanGenX64.Execute

set_option autoImplicit false

def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  let request : LeanGen.X64.Request ← IO.ofExcept (Lean.Json.parse input >>= Lean.fromJson?)
  match request with
  | .render plan => IO.println (Kraken.X64.toATT (← IO.ofExcept (LeanGen.X64.prepare plan)))
  | .execute plan call =>
    let program ← IO.ofExcept (LeanGen.X64.prepare plan)
    let result ← IO.ofExcept (LeanGen.X64.run program call)
    IO.println (Lean.toJson result).compress
