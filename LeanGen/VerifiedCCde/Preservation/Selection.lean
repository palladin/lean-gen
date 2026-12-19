import LeanGen.VerifiedCCde.Preservation.ObjectRead

/-! Successful projections use the same member and row size in the builder
and the linked C unit, even if later declarations add more layouts. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Cde (Ty Dim Field)
variable {env : Dim.Env} {Γ : Atlas} {w : World} {f : Store} {p : Place} {mb : Member}
    {s u : Context} {t v : Ty} {x : t.denoteIn env} {sz n id j : Nat}
    {a i e : Expr} {cs ds : Array Composite} {ty : QualType}

theorem layout_lookup (le : List.IsPrefix cs.toList ds.toList) {c : Composite}
    (get : cs[id]? = some c) : ds[id]? = some c := by
  obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp get
  obtain ⟨tail,eq⟩ := le
  have above : ds.toList[id]? = some c := by
    rw [← eq,List.getElem?_append_left (by simpa using lt)]
    simpa using get
  simpa using above

theorem member_lookup (le : List.IsPrefix cs.toList ds.toList)
    (get : memberOf cs id j = some mb) : memberOf ds id j = some mb := by
  unfold memberOf at *
  cases entry : cs[id]? <;> simp only [entry] at get
  · contradiction
  rw [layout_lookup le entry]
  exact get

theorem Leaf.lookup (leaf : Leaf ty) (le : List.IsPrefix cs.toList ds.toList)
    (get : leafSize cs ty = some n) : leafSize ds ty = some n := by
  cases leaf with
  | integer | pointer => exact get
  | record id =>
    change compSize cs id = _ at get
    change compSize ds id = _
    unfold compSize at *
    cases entry : cs[id]? <;> simp only [entry] at get
    · contradiction
    rw [layout_lookup le entry]
    exact get

theorem Leaf.address (h : Leaf a.ty) : objectAddress a = address a := by
  unfold objectAddress
  generalize a.ty = t at *
  cases h <;> rfl

theorem field_ok (h : field a j s = .ok (e,u)) :
    s = u ∧ ∃ d id mb, deref a = .ok d ∧ d.ty.ty = .composite id ∧
      memberOf s.composites id j = some mb ∧ e = objectAddress (lval mb.type (.member d id j)) := by
  unfold field at h
  obtain ⟨d,o,first,h⟩ := bind_ok h
  obtain ⟨rfl,hd⟩ := ofExcept_ok first
  cases td : d.ty.ty <;> simp only [td] at h <;> try contradiction
  rename_i id
  have get_s : (get : Build Context) s = .ok (s,s) := rfl
  simp only [StateT.bind, bind, get_s, Except.bind] at h
  cases entry : s.composites[id]? with
  | none => simp only [entry] at h; contradiction
  | some c =>
    simp only [entry] at h
    cases select : c.members[j]? <;> simp only [select] at h <;> try contradiction
    cases h
    exact ⟨rfl,d,id,_,hd,td,by simp [memberOf,entry,select],rfl⟩

theorem sizeof_leaf (ok : sizeof ty s = .ok (sz,u)) :
    s = u ∧ leafSize s.composites ty = some sz := by
  have get_s : (get : Build Context) s = .ok (s,s) := rfl
  simp only [sizeof, StateT.bind, bind, get_s, Except.bind] at ok
  cases hh : LeanCFrontend.Check.sizeOfTy .x86_64_linux (program #[] s.composites) ty.ty <;>
    simp only [hh] at ok <;> cases ok
  exact ⟨rfl,hh⟩

def rowIndex (i : Expr) (count : Nat) :=
  if count == 1 then i else arith .mul i (literal count)

theorem row_ok (ta : a.ty = ptr ty) (h : arrayElement t a i s = .ok (e,u)) :
    s = u ∧ ∃ count width, stride t = .ok count ∧ leafSize s.composites ty = some width ∧
      e = value a.ty (.ptrAdd a (rowIndex i count) width false) := by
  unfold arrayElement at h
  obtain ⟨count,_,first,last⟩ := bind_ok h
  obtain ⟨rfl,step⟩ := ofExcept_ok first
  unfold element at last
  simp only [ta,ptr,qual] at last
  obtain ⟨width,_,size,ret⟩ := bind_ok last
  obtain ⟨rfl,get⟩ := sizeof_leaf size
  obtain ⟨rfl,rfl⟩ := pure_ok ret
  exact ⟨rfl,count,width,step,get,by rw [ta]; rfl⟩

theorem Contents.select (h : Contents env Γ w f.mem t x p sz) (sel : Field t v)
    (addr : Points w f a p) (ok : field a sel.index s = .ok (e,s))
    (valid : Valid env Γ w s f) :
    ∃ id mb, p.ty = qual (.composite id) ∧ memberOf Γ.layouts id sel.index = some mb ∧
      Points w f e (p.field mb) := by
  obtain ⟨_,d,id,mb,hd,td,get,rfl⟩ := field_ok ok
  obtain ⟨d',hd',place⟩ := addr.dest
  rw [hd] at hd'; cases hd'
  have member := member_lookup valid.included get
  cases h with
  | atom img => cases sel <;> cases img
  | array => cases sel
  | @record _ _ _ _ id' sz x parts ty desc within cells =>
    rw [place.type,ty] at td
    change CType.composite id' = _ at td
    have eq := CType.composite.inj td
    subst id
    rw [desc.get sel] at member
    cases member
    have lookup := desc.get sel
    refine ⟨id',_,ty,lookup,?_⟩
    have picked : memberOf (w.program.comps f.act.unit) id' sel.index =
        some (parts sel).member := valid.program ▸ lookup
    have name := PlainName.field place.named picked (desc.plain sel)
    have pos := place.val.member place.cat picked
      (show compSize (w.program.comps f.act.unit) id' = some sz by rw [valid.program]; exact desc.size)
      (Nat.le_trans (Nat.le_add_right ..) (desc.fits sel)) within
    have selected : Designates w f (lval (parts sel).member.type (.member d id' sel.index))
        (p.field (parts sel).member) := ⟨rfl,rfl,.member ..,name.named,pos⟩
    rw [Leaf.address (a := lval (parts sel).member.type (.member d id' sel.index)) (desc.leaf sel)]
    exact selected.address name (desc.plain sel) (by intro _ _ he; cases he)

theorem SizeValue.row {count bound : Nat} (h : SizeValue w f i j)
    (lt : j < bound) (small : bound * count < 2 ^ 64) :
    SizeValue w f (rowIndex i count) (j * count) := by
  unfold rowIndex
  split
  · rename_i eq
    rw [beq_iff_eq.mp eq,Nat.mul_one]
    exact h
  · have fits : count < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (by simpa using Nat.mul_le_mul_right count (show 1 ≤ bound by omega)) small
    exact h.mul (.literal fits)
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt lt)) small)

theorem Contents.row {dim : Dim} {xs : Vector (t.denoteIn env) (dim.eval env)}
    (h : Contents env Γ w f.mem (.array dim t) xs p sz)
    (idx : Fin (dim.eval env)) (addr : Points w f a p) (index : SizeValue w f i idx.val)
    (ok : arrayElement t a i s = .ok (e,s)) (valid : Valid env Γ w s f) :
    ∃ count width, stride t = .ok count ∧ leafSize Γ.layouts p.ty = some width ∧
      Points w f e (p.row idx count width) := by
  obtain ⟨_,count,width,step,found,rfl⟩ := row_ok addr.type ok
  cases h with
  | atom img => cases img
  | array st size leaf _ small within cells =>
    rw [st] at step; cases step
    have eq := leaf.lookup valid.included found
    rw [size] at eq; cases eq
    refine ⟨_,_,st,size,addr.offset (index.row idx.isLt small) (within.smaller ?_)⟩
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt idx.isLt)

end LeanGen.VerifiedCCde.Preservation
