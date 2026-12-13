import LeanGen.Kraken.Target
import LeanGen.Examples.Strymonas
import LeanGen.Examples.SDR

/-! Strymonas kernels and finite software-defined radio specifications. -/

set_option autoImplicit false

namespace LeanGen.Examples

export Strymonas (compileModule)

def renderModule : IO String := do
  let target ← IO.ofExcept NativeTarget.host
  target.render (← IO.ofExcept (compileModule target.compiler))

end LeanGen.Examples
