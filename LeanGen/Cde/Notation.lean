import LeanGen.Cde

/-! Optional operators for tagless-final kernels. Enable with
`open scoped LeanGen.Cde`. Arithmetic selects the kernel's final interpretation;
`target += value` constructs an object-language statement.
-/

set_option autoImplicit false

namespace LeanGen.Cde

scoped instance (B : Cde) {σ : Type} : Add (B.Exp σ UInt32) where
  add := B.add

scoped instance (B : Cde) {σ : Type} : Mul (B.Exp σ UInt32) where
  mul := B.mul

scoped instance (B : Cde) {σ : Type} : Sub (B.Exp σ UInt32) where
  sub := B.sub

scoped infix:25 " += " => Cde.addAssign _

end LeanGen.Cde
