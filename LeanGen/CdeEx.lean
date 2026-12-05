import LeanGen.Cde

/-! The numeric family interface from Strymonas `Cde_ex`. Different families share the
same expressions, locations and statements and can be used together in a kernel. -/

set_option autoImplicit false

namespace LeanGen

/-- Arithmetic and ordered comparisons at one object scalar type. -/
class CdeEx.Num (B : Cde) (α : Type) where
  lit {σ : Type} : α → B.Exp σ α
  neg {σ : Type} : B.Exp σ α → B.Exp σ α
  add {σ : Type} : B.Exp σ α → B.Exp σ α → B.Exp σ α
  sub {σ : Type} : B.Exp σ α → B.Exp σ α → B.Exp σ α
  mul {σ : Type} : B.Exp σ α → B.Exp σ α → B.Exp σ α
  equal {σ : Type} : B.Exp σ α → B.Exp σ α → B.Exp σ Bool
  lt {σ : Type} : B.Exp σ α → B.Exp σ α → B.Exp σ Bool

/-- Numeric capabilities provided by an extended final interpreter. -/
class CdeEx (B : Cde) where
  num {α : Type} : Cde.Scalar α → CdeEx.Num B α
  quotient {σ α : Type} : Cde.Scalar α → B.Exp σ α → B.Exp σ α → B.Exp σ α
  convert {σ α β : Type} : Cde.Scalar α → Cde.Scalar β → B.Exp σ α → B.Exp σ β

namespace CdeEx

variable {σ α β : Type}

instance (priority := low) (B : Cde) [CdeEx B] [k : Cde.HasScalar α] : Num B α :=
  CdeEx.num k.type

/-- The original word interface also works with a base-only interpreter. -/
instance (B : Cde) : Num B UInt32 where
  lit := B.u32
  neg x := B.sub (B.u32 0) x
  add := B.add
  sub := B.sub
  mul := B.mul
  equal := B.equal
  lt x y := B.gt y x

/-- Add at the local's scalar precision, then write it back. -/
def Num.addAssign {B : Cde} (n : Num B α) (target : B.Mut σ α) (x : B.Exp σ α) : B.Stm σ Unit :=
  B.assign target (n.add (B.dref target) x)

/-- Machine division. Integer division by zero gives zero and signed division truncates
towards zero. Floating-point division uses IEEE arithmetic. -/
def div (B : Cde) [CdeEx B] [k : Cde.HasScalar α] (x y : B.Exp σ α) : B.Exp σ α :=
  CdeEx.quotient k.type x y

/-- Explicit scalar conversion in the object program. -/
def cast (B : Cde) [CdeEx B] (β : Type) [src : Cde.HasScalar α] [dst : Cde.HasScalar β]
    (x : B.Exp σ α) : B.Exp σ β :=
  CdeEx.convert src.type dst.type x

end CdeEx
end LeanGen
