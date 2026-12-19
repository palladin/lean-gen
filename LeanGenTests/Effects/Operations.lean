/-! Two independent operations shared by ordinary Lean and staged kernels. -/

set_option autoImplicit false

namespace LeanGenTests.Effects

/-- A draw produces a fresh word each time the action runs. -/
structure Random (Draw : Type) where
  nextUInt32 : Draw

/-- The handler chooses how to observe each integer, in program order. -/
structure Console (Value Action : Type) where
  printInt : Value → Action

end LeanGenTests.Effects
