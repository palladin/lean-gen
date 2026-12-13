import LeanGen.Semantics

set_option autoImplicit false

namespace LeanGen.Examples.SDR

/-- Typed math operations used by the two FM demodulators. -/
structure F32Math (C : Cde) where
  atan : {σ : Cde.Region} → C.Exp σ .f32 → C.Exp σ .f32
  atan2 : {σ : Cde.Region} → C.Exp σ .f32 → C.Exp σ .f32 → C.Exp σ .f32

def F32Math.eval : F32Math Semantics.backend where
  atan x s := do return (← x s).atan
  atan2 y x s := do return (← y s).atan2 (← x s)

end LeanGen.Examples.SDR
