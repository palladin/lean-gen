import LeanGen.VerifiedCCde.Preservation.ObjectRead

/-! Byte ranges for nested subobjects. A write preserves the interpretation
of sibling array elements and disjoint record members. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Cde (Ty Dim Region Location Field)
open VerifiedCC.Spike (AByte)

variable {env : Dim.Env} {Γ : Atlas} {w : World} {m m' : Mem} {p : Place} {t u v : Ty}
    {x : t.denoteIn env} {sz lo b : Nat} {bs : List AByte} {r : Region}

theorem InBounds.frame {d pos : Nat} (h : InBounds m d pos)
    (eq : m'.blocks d = m.blocks d) : InBounds m' d pos := by
  obtain ⟨blk,hb,rest⟩ := h
  exact ⟨_,eq.trans hb,rest⟩

theorem InBounds.write {d pos : Nat} (h : InBounds m d pos) :
    InBounds (writeBytes m b lo bs) d pos := by
  by_cases same : d = b
  · subst d
    obtain ⟨blk,hb,rest⟩ := h
    exact ⟨Mem.setBytes blk lo bs,by simp [writeBytes,hb,Mem.update],rest⟩
  · exact h.frame (write_other same)

theorem Contents.frame (h : Contents env Γ w m t x p sz)
    (eq : m'.blocks p.b = m.blocks p.b) :
    Contents env Γ w m' t x p sz := by
  induction h with
  | atom img dt enc =>
    obtain ⟨blk,hb,rest⟩ := enc
    exact .atom img dt ⟨_,eq.trans hb,rest⟩
  | array step size leaf numeric small within _ ih =>
    exact .array step size leaf numeric small (within.frame eq) (fun i => ih i eq)
  | record ty desc within _ ih =>
    exact .record ty desc (within.frame eq) (fun sel => ih sel eq)

theorem Contents.disjoint (h : Contents env Γ w m t x p sz)
    (sep : p.off + sz ≤ lo ∨ lo + bs.length ≤ p.off) :
    Contents env Γ w (writeBytes m b lo bs) t x p sz := by
  induction h with
  | atom img dt enc => exact .atom img dt (enc.frame (.inr sep))
  | @array _ n p count width _ step size leaf numeric small within _ ih =>
    refine .array step size leaf numeric small within.write ?_
    intro i
    apply ih
    have le := Nat.mul_le_mul_right (count*width) i.isLt
    rw [Nat.succ_mul] at le
    simp only [Place.row,Place.atOffset,Nat.mul_assoc]
    omega
  | record ty desc within _ ih =>
    refine .record ty desc within.write ?_
    intro u sel
    apply ih
    have le := desc.fits sel
    simp only [Place.field,Place.atOffset]
    omega

def fieldPut (sel : Field t u) (y : u.denoteIn env) (x : t.denoteIn env) : t.denoteIn env :=
  ((Semantics.fieldLocation (types := .ofEnv env) (σ := t.denoteIn env × Unit) sel Location.fst).set
    y (x,())).1

theorem field_set {σ : Type} (sel : Field t u) (a : Location σ (t.denoteIn env))
    (y : u.denoteIn env) (st : σ) :
    (Semantics.fieldLocation (types := .ofEnv env) sel a).set y st =
      a.set (fieldPut sel y (a.get st)) st := by
  induction sel generalizing σ with
  | here => rfl
  | there sel ih =>
    rw [Semantics.fieldLocation, ih]
    conv => rhs; unfold fieldPut; rw [Semantics.fieldLocation, ih]
    rfl

theorem field_same (sel : Field t u) (y : u.denoteIn env) (x : t.denoteIn env) :
    fieldValue sel (fieldPut sel y x) = y := by
  let loc := Semantics.fieldLocation (types := .ofEnv env) (σ := t.denoteIn env × Unit) sel Location.fst
  have pair : (fieldPut sel y x, ()) = loc.set y (x,()) := rfl
  exact (congrArg loc.get pair).trans (loc.get_set y _)

theorem field_ne (sel : Field t u) (other : Field t v) (ne : sel.index ≠ other.index)
    (y : u.denoteIn env) (x : t.denoteIn env) :
    fieldValue other (fieldPut sel y x) = fieldValue other x := by
  induction sel generalizing v with
  | here =>
    cases other with
    | here => exact (ne rfl).elim
    | there f =>
      unfold fieldValue
      rw [Semantics.fieldLocation,field_get,field_get]
      rfl
  | there sel ih =>
    have put : fieldPut (.there sel) y x = (x.1, fieldPut sel y x.2) := by
      conv => lhs; unfold fieldPut; rw [Semantics.fieldLocation,field_set]
      rfl
    rw [put]
    cases other with
    | here => rfl
    | there f =>
      unfold fieldValue
      rw [Semantics.fieldLocation,field_get,field_get]
      exact ih f (fun eq => ne (congrArg Nat.succ eq)) y x.2

theorem field_unique (sel : Field t u) (other : Field t v) (eq : sel.index = other.index) :
    u = v ∧ HEq sel other := by
  induction sel generalizing v with
  | here =>
    cases other <;> simp [Field.index] at eq
    exact ⟨rfl,HEq.rfl⟩
  | there sel ih =>
    cases other with
    | here => simp [Field.index] at eq
    | there f =>
      obtain ⟨rfl,same⟩ := ih f (Nat.succ.inj eq)
      cases eq_of_heq same
      exact ⟨rfl,HEq.rfl⟩

/-- The changed bytes lie inside the selected subobject. This fact
propagates outwards along the same typed path as a Cde update. -/
def Change (env : Dim.Env) (Γ : Atlas) (w : World) (m : Mem)
    (lo : Nat) (bs : List AByte) (t : Ty) (x y : t.denoteIn env) (p : Place) :=
  ∀ sz, Contents env Γ w m t x p sz →
    p.off ≤ lo ∧ lo + bs.length ≤ p.off + sz ∧
    Contents env Γ w (writeBytes m p.b lo bs) t y p sz

theorem Change.atom {y : t.denoteIn env} {z : Val} {c : Chunk} {al : Nat}
    (img : Image env Γ w t y p.ty z) (dt : DataType w p.ty c al)
    (enc : Encoding c z bs) : Change env Γ w m p.off bs t x y p := by
  intro sz h
  have byVal := img.byValue
  cases h with
  | array | record => cases byVal
  | atom _ prev before =>
    obtain ⟨rfl,rfl⟩ := prev.eq dt
    exact ⟨Nat.le_refl _,by simp [enc.length],.atom img prev (before.writable.written enc)⟩

theorem Change.member (sel : Field t u) {y : u.denoteIn env} {id : Nat} {mb : Member}
    (ty : p.ty = qual (.composite id)) (got : memberOf Γ.layouts id sel.index = some mb)
    (hit : Change env Γ w m lo bs u (fieldValue sel x) y (p.field mb)) :
    Change env Γ w m lo bs t x (fieldPut sel y x) p := by
  intro sz h
  cases h with
  | atom img => cases sel <;> cases img
  | array => cases sel
  | @record name t rest _ id' sz x parts eq desc within cells =>
    rw [ty] at eq
    simp [qual] at eq
    subst id
    rw [desc.get sel] at got
    cases got
    obtain ⟨left,right,updated⟩ := hit _ (cells sel)
    have fit := desc.fits sel
    simp only [Place.field,Place.atOffset] at left right
    refine ⟨by omega,by omega,.record ty desc within.write ?_⟩
    intro v other
    by_cases same : sel.index = other.index
    · obtain ⟨rfl,heq⟩ := field_unique sel other same
      cases eq_of_heq heq
      rw [field_same]
      exact updated
    · rw [field_ne sel other same]
      apply (cells other).disjoint
      simp only [Place.field,Place.atOffset]
      rcases Nat.lt_or_gt_of_ne same with earlier|later
      · have order := desc.ordered sel other
        omega
      · have order := desc.ordered other sel
        omega

theorem Change.element {n : Dim} {xs : Vector (t.denoteIn env) (n.eval env)} {y : t.denoteIn env}
    {count width : Nat} (i : Fin (n.eval env)) (step : stride t = .ok count)
    (size : leafSize Γ.layouts p.ty = some width)
    (hit : Change env Γ w m lo bs t xs[i] y (p.row i count width)) :
    Change env Γ w m lo bs (.array n t) xs (xs.set i y) p := by
  intro sz h
  cases h with
  | atom img => cases img
  | array st eq leaf numeric small within cells =>
    rw [st] at step; cases step
    rw [eq] at size; cases size
    obtain ⟨left,right,updated⟩ := hit _ (cells i)
    simp only [Place.row,Place.atOffset,Nat.mul_assoc] at left right
    have upto := Nat.mul_le_mul_right (count*width) i.isLt
    rw [Nat.succ_mul] at upto
    refine ⟨by omega,by omega,.array st eq leaf numeric small within.write ?_⟩
    intro j
    change Contents _ _ _ _ _ (xs.set i.val y i.isLt)[j.val] _ _
    by_cases same : i.val = j.val
    · cases Fin.ext same
      simp only [Vector.getElem_set_self]
      exact updated
    · rw [Vector.getElem_set_ne i.isLt j.isLt same]
      apply (cells j).disjoint
      simp only [Place.row,Place.atOffset,Nat.mul_assoc]
      rcases Nat.lt_or_gt_of_ne same with earlier|later
      · have order := Nat.mul_le_mul_right (count*width) earlier
        rw [Nat.succ_mul] at order
        omega
      · have order := Nat.mul_le_mul_right (count*width) later
        rw [Nat.succ_mul] at order
        omega

end LeanGen.VerifiedCCde.Preservation
