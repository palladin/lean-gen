import LeanGen.CdeTop.Kernel

/-! Procedure binders for ordinary inputs followed by one writable array.
The statement under the final binder uses the same derivation as any kernel. -/

set_option autoImplicit false

namespace LeanGen.CdeTop
open Cde (Dim Scalar Region Suffix)

abbrev ArrayScope (k : Scalar) (n : Dim) :=
  Region.local (.array n (.scalar k)) .empty

namespace Operations

variable {A B : Operations} {k r : Scalar}

abbrev OutputBody (C : Operations) (k r : Scalar) :=
  {n : Dim} → C.Local (ArrayScope k n) (.array n (.scalar k)) →
    C.Stm (ArrayScope k n) (.scalar r)

/-- Pair the formal parameters in declaration order. The last binder
introduces a writable place in both interpretations. -/
inductive Writes : Relation A B → (ps : List Param) →
    A.Proc ps r (some k) → B.Proc ps r (some k) → Prop where
  | scalar {R : Relation A B} {j : Scalar} {ps : List Param} {f g} (hint : String) :
      (∀ {x : A.Exp .empty (.scalar j)} {y}, Writes (R.bind x y) ps (f x) (g y)) →
      Writes R (.base j :: ps) (A.argBase hint f) (B.argBase hint g)
  | array {R : Relation A B} {j : Scalar} {ps : List Param} (hint : String)
      {f : {n : Dim} → A.Exp .empty (.array n (.scalar j)) → A.Proc ps r (some k)}
      {g : {n : Dim} → B.Exp .empty (.array n (.scalar j)) → B.Proc ps r (some k)} :
      (∀ n {x : A.Exp .empty (.array n (.scalar j))} {y},
        Writes (R.bind x y) ps (@f n x) (@g n y)) →
      Writes R (.array j :: ps) (A.argArray .read hint @f) (B.argArray .read hint @g)
  | output {R : Relation A B} (hint : String) {f : OutputBody A k r} {g : OutputBody B k r} :
      (∀ n home (path : Suffix home (ArrayScope k n))
        {x : A.Exp (ArrayScope k n) (.ptr (.array n (.scalar k)) home)} {y},
        Derives (R.bind x y) (.stm (ArrayScope k n) (.scalar r))
          (@f n ⟨home,path,x⟩) (@g n ⟨home,path,y⟩)) →
      Writes R [] (A.argArray .write hint @f) (B.argArray .write hint @g)

end Operations

/-- Construction evidence for the existing CdeTop writable procedure API. -/
def BuiltWritable {ps : List Param} {k r : Scalar} (p : (C : CdeTop) → C.Proc ps r (some k)) :=
  ∀ (A B : CdeTop) (R : Operations.Relation A B), Operations.Writes R ps (p A) (p B)

macro "cde_writable" : tactic =>
  `(tactic| (
    repeat' first
      | apply Operations.Writes.scalar
      | apply Operations.Writes.array
      | apply Operations.Writes.output
      | intro _
    cde_derivation))

end LeanGen.CdeTop
