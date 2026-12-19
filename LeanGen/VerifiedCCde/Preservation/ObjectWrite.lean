import LeanGen.VerifiedCCde.Preservation.StackWrite
import LeanGen.VerifiedCCde.Preservation.Environment
import LeanGen.VerifiedCCde.Preservation.StorageRules

/-! The generated assignment stores a complete by-value object. The proof
allows both operand orders and the pending-store reduction of VerifiedCC. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Cde (Region Ty Dim ByValue Suffix)
open VerifiedCC.Spike (AByte)

variable {env : Dim.Env} {Γ : Atlas} {w : World} {f : Store} {ρ r : Region}
    {t : Ty} {p : Place} {loc : Ref env r t} {st : r.denoteIn env}
    {x : t.denoteIn env} {a d e : Expr} {s u : Context} {c : Chunk} {al sz : Nat}

/-- Encode the actual C value of the operand. The scalar case carries its
observed bits through the write, even if several bit patterns decode alike. -/
theorem image_of_value (lp : LP64 w) (plain : ByValue t)
    (value : MeaningOf env Γ w t f e x) :
    ∃ z c al bs, Image env Γ w t x e.ty z ∧ DataType w e.ty c al ∧ Encoding c z bs ∧
      Settles ⟨w.program,f.act⟩ f.mem (isValue z) (.src e) := by
  cases plain with
  | scalar k =>
    obtain ⟨bits,h,eq⟩ := value
    have fits : bits.toNat < 2 ^ (8 * bytes k) := by rw [bytes_width]; exact bits.isLt
    refine ⟨_,_,_,_,?_,h.type.symm ▸ DataType.scalar lp k,Encoding.integer fits,h.val⟩
    rw [h.type]
    exact .scalar ⟨bits.isLt,eq⟩
  | index =>
    change SizeValue w f e x at value
    refine ⟨_,.int 8 false,8,_,?_,by rw [value.type]; exact DataType.scalar lp .u64,Encoding.integer value.fits,value.val⟩
    rw [value.type]
    exact .index value.fits
  | fin n =>
    change SizeValue w f e x.val at value
    refine ⟨_,.int 8 false,8,_,?_,by rw [value.type]; exact DataType.scalar lp .u64,Encoding.integer value.fits,value.val⟩
    rw [value.type]
    exact .fin value.fits
  | bool =>
    change Flag w f e x at value
    have dt : DataType w flag (.int 4 true) 4 := by
      refine ⟨.inl ⟨_,rfl⟩,rfl,?_⟩
      rw [show w.program.target = .x86_64_linux from lp]
      rfl
    refine ⟨_,_,_,_,?_,value.type.symm ▸ dt,Encoding.flag x,value.val⟩
    rw [value.type]
    exact .bool x
  | ptr =>
    obtain ⟨q,h,dt,addr⟩ := value
    refine ⟨_,_,_,_,?_,addr.type.symm ▸ dt,Encoding.pointer q.ptr,addr.val⟩
    rw [addr.type]
    exact .pointer h dt

theorem Contents.writable (plain : ByValue t) (h : Contents env Γ w f.mem t x p sz)
    (dt : DataType w p.ty c al) : Writable f.mem p.b p.off c al := by
  cases h with
  | array | record => cases plain
  | atom _ prev enc =>
    obtain ⟨rfl,rfl⟩ := prev.eq dt
    exact enc.writable

def SamePointer (t : Ty) (a b : QualType) :=
  ∀ u r, t = .ptr u r → a = b

theorem storeValue_ok (h : storeValue t d e s = .ok ((),u)) :
    SamePointer t d.ty e.ty ∧ emit (assign d e) s = .ok ((),u) := by
  cases t with
  | ptr =>
    simp only [storeValue] at h
    split at h
    · exact ⟨fun _ _ _ => by assumption,h⟩
    · contradiction
  | _ =>
    refine ⟨?_,h⟩
    intro _ _ he
    cases he

theorem Image.matching {v z : Val} {ty ty' : QualType} {y : t.denoteIn env}
    (img : Image env Γ w t x ty v) (src : Image env Γ w t y ty' z) (same : SamePointer t ty ty') :
    ty = ty' := by
  cases img <;> cases src <;> first | rfl | exact same _ _ rfl

theorem Contents.matching {ty : QualType} {z : Val} {y : t.denoteIn env}
    (h : Contents env Γ w f.mem t x p sz) (img : Image env Γ w t y ty z)
    (same : SamePointer t p.ty ty) : p.ty = ty := by
  have plain := img.byValue
  cases h with
  | array | record => cases plain
  | atom other => exact other.matching img same

def Store.updateAt (f : Store) (p : Place) (bs : List AByte) : Store :=
  { f with mem := writeBytes f.mem p.b p.off bs }

/-- The postcondition receives the updated stack, and the identity and
encoding of the changed location for framing other parts of the activation. -/
theorem Alias.assign {Q : Config → Prop} {k : Cont} {stk : List Frame}
    (lp : LP64 w) (unique : Distinct Γ) (live : Stack env Γ w f.mem r st)
    (path : Alias env Γ loc p) (lhs : Designates w f d p)
    (plain : ByValue t) (value : MeaningOf env Γ w t f e x) (same : SamePointer t d.ty e.ty)
    (after : ∀ bs, (∀ k, t = .scalar k → NumericBytes bs) → Stack env Γ w (f.updateAt p bs).mem r (loc.set x st) →
      Reaches w Q ((f.updateAt p bs).atStmt .null k stk)) :
    Reaches w Q (f.atStmt (VerifiedCCde.assign d e) k stk) := by
  obtain ⟨z,c,al,bs,img,dt,enc,val⟩ := image_of_value lp plain value
  obtain ⟨_,cell⟩ := path.contents live
  rw [lhs.type] at same
  rw [← cell.matching img same] at dt img
  have post := path.write unique live (Change.atom img dt enc)
  have numeric : ∀ k, t = .scalar k → NumericBytes bs := by
    intro k eq
    subst t
    generalize p.ty = ty at img
    cases img
    cases enc
    intro byte mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    exact ⟨_,rfl⟩
  refine Reaches.bind (P := Reaches w Q) (Reaches.of_exec ?_) (fun _ h => h)
  exact (lhs.access dt).assign (cell.writable plain dt)
    enc lhs.val lhs.shape val (.done (after bs numeric post))

end LeanGen.VerifiedCCde.Preservation
