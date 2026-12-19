import LeanGen.VerifiedCCde.Preservation.Empty

/-! Cde's by-value expressions can be copied to a C variable or used
as the result of a conditional. Representation is fixed before a later
read, including for noncanonical floating-point encodings. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open VerifiedCC.Spike (AByte)

inductive ResultExpr : Expr → Prop
  | read (v : LocalVar) : ResultExpr (VerifiedCCde.read (varExpr v))
  | choice (p a b : Expr) : ResultExpr (conditional p a b)

def Material {α : Type} (w : World) (V : ValueRel α) : Prop :=
  ∀ f e x, V f e x → ∃ z c al bs, DataType w e.ty c al ∧ Encoding c z bs ∧
    Settles ⟨w.program,f.act⟩ f.mem (isValue z) (.src e) ∧
    ∀ (g : Store) (d : Expr), d.ty = e.ty → ResultExpr d →
      Settles ⟨w.program,g.act⟩ g.mem (isValue z) (.src d) → V g d x

variable {α : Type} {w : World} {V : ValueRel α} {k : Cde.Scalar} {n al : Nat}
    {ty : QualType} {c : Chunk} {f : Store} {p a b : Expr} {z : Bool} {v : α}

theorem DataType.notArray (h : DataType w ty c al) (cs : Array Composite) :
    ¬ ArrIn cs ty.ty := by
  rcases h.kind with ⟨_,eq⟩ | ⟨_,eq⟩ <;> rw [eq] <;> intro bad <;> cases bad

theorem DataType.scalar (lp : LP64 w) (k : Cde.Scalar) :
    DataType w (VerifiedCCde.scalar k) (.int (bytes k) false) (bytes k) := by
  obtain ⟨i,ty,_⟩ := intTy_ty (scalar_int k)
  exact ⟨.inl ⟨i,ty⟩,(scalar_plain k).2,scalar_access lp k⟩

theorem Material.scalar (lp : LP64 w) (k : Cde.Scalar) : Material w (scalarMeaning w k) := by
  rintro f e x ⟨v,h,eq⟩
  have fit : v.toNat < 2 ^ (8 * bytes k) := by rw [bytes_width]; exact v.isLt
  refine ⟨_,_,_,_,h.type.symm ▸ DataType.scalar lp k,Encoding.integer fit,h.val,?_⟩
  exact fun _ _ he _ val => ⟨v,⟨he.trans h.type,val⟩,eq⟩

theorem Material.index (lp : LP64 w) : Material w (SizeValue w) := by
  intro f e x h
  have ty : DataType w e.ty (.int 8 false) 8 := h.type.symm ▸ DataType.scalar lp .u64
  refine ⟨_,_,_,_,ty,Encoding.integer h.fits,h.val,?_⟩
  exact fun _ _ he _ val => ⟨he.trans h.type,val,h.fits⟩

theorem Material.fin (lp : LP64 w) (n : Nat) :
    Material w (fun f e (i : Fin n) => SizeValue w f e i.val) :=
  fun f e i h => Material.index lp f e i.val h

theorem Material.flag (lp : LP64 w) : Material w (Flag w) := by
  intro f e x h
  have ty : DataType w e.ty (.int 4 true) 4 := by
    rw [h.type]
    refine ⟨.inl ⟨.int,rfl⟩,rfl,?_⟩
    rw [show w.program.target = .x86_64_linux from lp]
    rfl
  refine ⟨_,_,_,_,ty,Encoding.flag x,h.val,?_⟩
  exact fun _ _ he _ val => ⟨he.trans h.type,val⟩

theorem Material.cond (copy : Material w V) (eq : a.ty = b.ty) (test : Flag w f p z)
    (value : V f (if z then a else b) v) : V f (conditional p a b) v := by
  obtain ⟨y,c,al,bs,ty,_,ev,lift⟩ := copy _ _ _ value
  have same : a.ty = (if z then a else b).ty := by split <;> first | rfl | exact eq
  refine lift f _ same (.choice ..) (Settles.cond ?_ test.val ev)
  rw [same]
  exact ty.notArray _

end LeanGen.VerifiedCCde.Preservation
