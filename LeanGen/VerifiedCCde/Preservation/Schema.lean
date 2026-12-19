import LeanGen.VerifiedCCde.Preservation.Paths

/-! The frontend and C semantics agree on element layout and on the total extent of every emitted object. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Cde (Ty Dim FieldType)
open Storage

def NaturalAlign (a : Nat) := a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 8

structure Extent where
  leaf : QualType
  count : Nat
  width : Nat
  align : Nat
  size : Nat

def Extent.single (ty : QualType) (sz al : Nat) : Extent :=
  ⟨ty,1,sz,al,sz⟩

def Extent.rows (d : Extent) (n : Nat) : Extent :=
  { d with count := n*d.count, size := n*d.size }

structure Schema (Γ : Atlas) (t : Ty) (ty : QualType) (d : Extent) : Prop where
  flat : Flat ty d.leaf d.count
  leaf : Leaf d.leaf
  step : stride t = .ok d.count
  numeric : ∀ k, t = .scalar k → d.leaf = scalar k
  member : FieldType t → ty = d.leaf ∧ d.count = 1
  width : objSize .x86_64_linux Γ.layouts d.leaf.ty = some d.width
  align : objAlign .x86_64_linux Γ.layouts d.leaf.ty = some d.align
  natural : NaturalAlign d.align
  positive : 0 < d.width
  many : 0 < d.count
  bytes : d.size = d.count*d.width
  divides : d.align ∣ d.width

variable {Γ : Atlas} {t : Ty} {ty : QualType} {n a b : Nat} {d d' : Extent}
    {env : Dim.Env} {w : World} {cs : Array Composite}

theorem NaturalAlign.pos (h : NaturalAlign a) : 0 < a := by unfold NaturalAlign at h; omega

theorem NaturalAlign.max (h : NaturalAlign a) (k : NaturalAlign b) : NaturalAlign (Max.max a b) := by
  unfold NaturalAlign at *; omega

theorem NaturalAlign.div (h : NaturalAlign a) (k : NaturalAlign b) (le : a ≤ b) : a ∣ b := by
  rcases h with rfl|rfl|rfl|rfl <;> rcases k with rfl|rfl|rfl|rfl <;> first | decide | omega

theorem Leaf.plain (l : Leaf ty) : ty.quals.volatile = false := by cases l <;> rfl

theorem Leaf.size (l : Leaf ty) :
    leafSize cs ty = objSize .x86_64_linux cs ty.ty := by cases l <;> rfl

def frontAlign (cs : Array Composite) (ty : QualType) :=
  LeanCFrontend.Check.alignOfTy .x86_64_linux (program #[] cs) ty.ty

theorem Leaf.alignment (l : Leaf ty) :
    frontAlign cs ty = objAlign .x86_64_linux cs ty.ty := by cases l <;> rfl

theorem Leaf.align_lookup (l : Leaf ty) (le : List.IsPrefix cs.toList Γ.layouts.toList)
    (get : frontAlign cs ty = some n) : objAlign .x86_64_linux Γ.layouts ty.ty = some n := by
  rw [l.alignment] at get
  cases l with
  | integer | pointer => exact get
  | record id =>
    change compAlign cs id = _ at get
    change compAlign Γ.layouts id = _
    unfold compAlign at *
    cases entry : cs[id]? <;> simp only [entry] at get
    · contradiction
    rw [layout_lookup le entry]
    exact get

theorem Flat.unique {leaf leaf' : QualType} (l : Flat ty leaf a) (r : Flat ty leaf' b) :
    leaf = leaf' ∧ a = b := by
  cases l with
  | one leaf =>
    cases r with
    | one => exact ⟨rfl,rfl⟩
    | many => cases leaf
  | many =>
    cases r with
    | one leaf => cases leaf
    | many => exact ⟨rfl,rfl⟩

theorem Schema.unique (l : Schema Γ t ty d) (r : Schema Γ t ty d') : d = d' := by
  obtain ⟨leaf,count⟩ := l.flat.unique r.flat
  have width := l.width
  have align := l.align
  rw [leaf,r.width] at width
  rw [leaf,r.align] at align
  have size := l.bytes
  rw [count,← Option.some.inj width,← r.bytes] at size
  cases d; cases d'; simp only at *; congr <;> first | assumption | exact (Option.some.inj width).symm | exact (Option.some.inj align).symm

theorem Schema.pos (h : Schema Γ t ty d) : 0 < d.size :=
  h.bytes.symm ▸ Nat.mul_pos h.many h.positive

theorem Schema.aligned (h : Schema Γ t ty d) : d.align ∣ d.size := by
  rw [h.bytes]; exact Nat.dvd_trans h.divides (Nat.dvd_mul_left _ _)

theorem Schema.size (h : Schema Γ t ty d) : objSize .x86_64_linux Γ.layouts ty.ty = some d.size := by
  rw [h.bytes]
  have width := h.width
  have flat := h.flat
  generalize d.leaf = leaf at flat width
  generalize d.count = count at flat ⊢
  cases flat with
  | one =>
    rw [Nat.one_mul]
    exact width
  | many =>
    cases leaf
    simp only [QualType.ty] at width
    simp only [qual,QualType.ty,objSize,width,Option.map_some]

theorem Schema.rows (h : Schema Γ t ty d) (pos : 0 < n) :
    Schema Γ (.array (.fixed n) t) (arrayType ty n) (d.rows n) := by
  refine ⟨by rw [h.flat.array]; exact .many h.leaf,h.leaf,?_,by intros; contradiction,?_,
    h.width,h.align,h.natural,h.positive,Nat.mul_pos pos h.many,?_,h.divides⟩
  · rw [stride,h.step]; rfl
  · intro field
    cases field with | value v => cases v
  · simp [Extent.rows,h.bytes,Nat.mul_assoc]

theorem Image.leaf {x : t.denoteIn env} {z : Val} (img : Image env Γ w t x ty z) : Leaf ty := by
  cases img with
  | @scalar k => cases k with
    | int j => cases j <;> exact .integer _
    | _ => exact .integer _
  | pointer => exact .pointer _
  | _ => exact .integer _

theorem Image.schema {x : t.denoteIn env} {z : Val} {c : Chunk} {al : Nat}
    (img : Image env Γ w t x ty z) (lp : LP64 w) (dt : DataType w ty c al) :
    Schema Γ t ty (.single ty c.size al) := by
  refine ⟨.one img.leaf,img.leaf,by cases img <;> rfl,?_,fun _ => ⟨rfl,rfl⟩,?_,?_,?_,?_,
    Nat.zero_lt_one,(Nat.one_mul _).symm,?_⟩
  · intro k eq; subst t; cases img; rfl
  all_goals
    have access := dt.access
    rw [show w.program.target = .x86_64_linux from lp] at access
    rcases valueType_cases img.basic with rfl|rfl|rfl|rfl|rfl|⟨elem,rfl⟩
    all_goals first
      | (cases access; first | rfl | exact Nat.dvd_refl _ | (unfold NaturalAlign; decide) | decide)
      | (obtain ⟨sz,eq⟩ := ptr_access access; rw [sz,eq]; simp only [Extent.single]
         first | rfl | exact Nat.dvd_refl _ | (unfold NaturalAlign; decide) | decide)

end LeanGen.VerifiedCCde.Preservation
