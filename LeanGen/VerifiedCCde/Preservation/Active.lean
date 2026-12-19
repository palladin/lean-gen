import LeanGen.VerifiedCCde.Preservation.Activation

/-! An expression's live temporaries are ordinary nonvolatile objects.
We track the block identifiers separately so that exiting a nested block can
free exactly its own storage. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open VerifiedCC.Proof.CStep
open VerifiedCC.Spike (AByte)

/-- The allocated size and alignment of an automatic object. Scalar
operations use the narrower `Automatic` interface below. -/
structure Resident (w : World) (f : Store) (v : LocalVar) (b : Nat) : Prop where
  bound : f.act.locals v.name = some b
  declared : f.act.localVar v.name = some v
  bytes : ∃ n, objSize w.program.target (w.program.comps f.act.unit) v.type.ty = some n ∧
    CellAt f.mem b n (localAlign w.program.target (w.program.comps f.act.unit) v)

def Active (w : World) (base : Nat) (f : Store) (name : String) (b : Nat) :=
  base ≤ b ∧ f.mem.isAlive b ∧ ∃ v, v.name = name ∧ Resident w f v b

def Retains (w : World) (base : Nat) (names : List String) (f g : Store) :=
  ∀ name ∈ names, ∀ b, Active w base f name b → Active w base g name b

variable {w : World} {base b d n : Nat} {f g : Store} {id : String}
    {names : List String} {xs : List AByte} {v : LocalVar} {ids : List Nat}

theorem Active.bound (h : Active w base f id b) : f.act.locals id = some b := by
  obtain ⟨_,_,_,rfl,slot⟩ := h
  exact slot.bound

theorem Active.resident (h : Active w base f v.name b) (decl : f.act.localVar v.name = some v) :
    Resident w f v b := by
  obtain ⟨_,_,u,name,slot⟩ := h
  have eq := slot.declared
  rw [name,decl] at eq
  cases eq
  exact slot

theorem Active.value (h : Active w base f v.name b) (lp : LP64 w)
    (plain : PlainLocal {v with notRegisterable := false})
    (decl : f.act.localVar v.name = some v) : Automatic w f v b := by
  obtain ⟨bound,_,_,found,cell⟩ := h.resident decl
  obtain ⟨_,_,sz,align,_,_,basic,access⟩ := plain.layout lp (w.program.comps f.act.unit)
  change objSize _ _ v.type.ty = some v.align at sz
  change localAlign w.program.target (w.program.comps f.act.unit) v = v.align at align
  rw [sz] at found
  cases found
  rw [align] at cell
  refine ⟨bound,decl,basic,⟨_,sz⟩,?_⟩
  intro c al ty
  obtain ⟨width,rfl⟩ := access c al ty.access
  obtain ⟨blk,hb,ok⟩ := cell
  exact ⟨blk,hb,by simpa [width] using ok,Nat.dvd_zero _,trivial⟩

theorem Active.auto (h : Active w base f v.name b) (lp : LP64 w) (plain : PlainLocal v)
    (decl : f.act.localVar v.name = some v) : Automatic w f v b :=
  h.value lp ⟨plain.data,plain.align,rfl⟩ decl

theorem Active.frame (h : Active w base f id b) (body : g.act.body = f.act.body)
    (unit : g.act.unit = f.act.unit) (name : g.act.locals id = f.act.locals id)
    (block : g.mem.blocks b = f.mem.blocks b) : Active w base g id b := by
  obtain ⟨lo,⟨blk,hb,live⟩,v,rfl,slot⟩ := h
  refine ⟨lo,⟨blk,block.trans hb,live⟩,v,rfl,name.trans slot.bound,?_,?_⟩
  · unfold Act.localVar; rw [body]; exact slot.declared
  · obtain ⟨sz,sized,old,get,ok⟩ := slot.bytes
    rw [unit]
    exact ⟨sz,sized,old,block.trans get,ok⟩

theorem Active.change (h : Active w base f id b) (d off : Nat) (xs : List AByte) :
    Active w base { f with mem := writeBytes f.mem d off xs } id b := by
  by_cases eq : b = d
  · subst d
    obtain ⟨lo,⟨blk,hb,live⟩,v,rfl,slot⟩ := h
    have wrote : (writeBytes f.mem b off xs).blocks b = some (Mem.setBytes blk off xs) := by
      simp [writeBytes,hb,Mem.update]
    obtain ⟨n,sz,old,get,ok⟩ := slot.bytes
    rw [hb] at get
    cases get
    exact ⟨lo,⟨_,wrote,live⟩,v,rfl,slot.bound,slot.declared,n,sz,_,wrote,ok⟩
  · exact h.frame rfl rfl rfl (write_other eq)

theorem Active.write (h : Active w base f id b) (d : Nat) (xs : List AByte) :
    Active w base (f.replace d xs) id b := h.change d 0 xs

theorem Active.reserve (lp : LP64 w) (h : Activation base f) (plain : PlainLocal v)
    (decl : f.act.localVar v.name = some v) :
    Active w base (f.reserveValue v) v.name f.mem.next := by
  obtain ⟨pos,_,sz,align,_⟩ := plain.layout lp (w.program.comps f.act.unit)
  refine ⟨h.below,⟨_,update_self _ _ _,rfl⟩,v,rfl,(plain.reserve lp decl).bound,decl,_,sz,?_⟩
  change CellAt _ _ _ (localAlign _ (w.program.comps f.act.unit) v)
  rw [align]
  exact cellAt_alloc pos (Nat.le_refl _) (Nat.dvd_refl _) pos

theorem Active.reserveOther (h : Active w base f id b) (ne : id ≠ v.name)
    (inv : Activation base f) : Active w base (f.reserveValue v) id b := by
  refine h.frame rfl rfl ?_ (alloc_blocks_ne (Nat.ne_of_lt (inv.bound h.bound)))
  simp [Store.reserveValue,Store.allocate,Act.bind,ne]

theorem Active.release (h : Active w base f id b) (outside : b ∉ ids) :
    Active w base (f.release ids) id b :=
  h.frame rfl rfl rfl (freeAll_other outside _)

theorem Active.slot (lp : LP64 w) {s : Context} (h : Active w base f (temporary s).name b)
    (decl : f.act.localVar (temporary s).name = some (temporary s)) :
    Slot w f (temporary s) b 8 8 := by
  have slot := h.auto lp ⟨by change decide (word = word) = true; simp, fun _ => rfl,rfl⟩ decl
  have ty : DataType w (temporary s).type (.int 8 false) 8 :=
    ⟨.inl ⟨.ulong,rfl⟩,rfl,scalar_access lp .u64⟩
  obtain ⟨blk,get,ok,_⟩ := slot.cell ty
  exact ⟨slot.bound,decl,rfl,rfl,ty.access,blk,get,ok⟩

theorem Retains.restrict {ys : List String} (h : Retains w base names f g) (sub : ys ⊆ names) :
    Retains w base ys f g := fun id mem => h id (sub mem)

inductive Occupied (w : World) (base : Nat) (f : Store) : List String → List Nat → Prop
  | nil : Occupied w base f [] []
  | cons {id : String} {b : Nat} {names : List String} {ids : List Nat} : Active w base f id b → Occupied w base f names ids →
      Occupied w base f (id :: names) (b :: ids)

theorem Occupied.retain (h : Occupied w base f names ids) (k : Retains w base names f g) :
    Occupied w base g names ids := by
  induction h with
  | nil => exact .nil
  | cons active tail ih =>
    exact .cons (k _ (by simp) _ active) (ih (k.restrict (by simp)))

theorem Occupied.cover (h : Occupied w base f names ids) (mem : id ∈ names) :
    ∃ b ∈ ids, Active w base f id b := by
  induction h with
  | nil => contradiction
  | cons active _ ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ⟨_,by simp,active⟩
    obtain ⟨b,hb,ok⟩ := ih rest
    exact ⟨b,List.mem_cons_of_mem _ hb,ok⟩

theorem Occupied.inverse (h : Occupied w base f names ids) (mem : b ∈ ids) :
    ∃ id ∈ names, Active w base f id b := by
  induction h with
  | nil => contradiction
  | cons active _ ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ⟨_,by simp,active⟩
    obtain ⟨i,hi,ok⟩ := ih rest
    exact ⟨i,List.mem_cons_of_mem _ hi,ok⟩

theorem Occupied.separate (h : Occupied w base f names ids) (inv : Activation base f)
    (name : f.act.locals id = some b) (outside : id ∉ names) : b ∉ ids := by
  intro mem
  obtain ⟨_,here,active⟩ := h.inverse mem
  exact outside (inv.unique active.bound name ▸ here)

theorem Occupied.live (h : Occupied w base f names ids) (inv : Activation base f)
    (unique : names.Nodup) : LiveDistinct f.mem ids := by
  constructor
  · induction h with
    | nil => exact .nil
    | cons active rest ih =>
      rw [List.nodup_cons] at unique ⊢
      exact ⟨Occupied.separate rest inv active.bound unique.1, ih unique.2⟩
  · intro b mem
    obtain ⟨_,_,active⟩ := h.inverse mem
    exact active.2.1

end LeanGen.VerifiedCCde.Preservation
