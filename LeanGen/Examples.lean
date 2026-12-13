import LeanGen.Kraken.Target
import LeanGen.Examples.Strymonas
import LeanGen.Examples.SDR

/-! Strymonas benchmarks, run-length encoding and finite software-defined radio kernels. -/

set_option autoImplicit false

namespace LeanGen.Examples

export Strymonas (compileModule)

def renderModule : IO String := do
  let target ← IO.ofExcept NativeTarget.host
  target.render (← IO.ofExcept (compileModule target.compiler))

end LeanGen.Examples
