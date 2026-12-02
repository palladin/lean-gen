/-! High-level Lean specification. This module imports no generator code. -/

set_option autoImplicit false

namespace LeanGen.Example

/-- Sum of squares, with modular UInt32 arithmetic. -/
def spec (xs : List UInt32) : UInt32 :=
  xs
    |>.map (fun x => x * x)
    |>.foldl (· + ·) 0

end LeanGen.Example
