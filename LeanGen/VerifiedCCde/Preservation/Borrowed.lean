import LeanGen.VerifiedCCde.Preservation.Placement
import LeanGen.VerifiedCCde.Preservation.Bindings

/-! Keep the two ABI cells and their buffer below a boundary separating
caller-owned memory from local allocations. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

structure Borrowed (f : Store) (k : Cde.Scalar) (xs : Array k.denote) (data base : Nat) : Prop
    extends Mutable f 0 k xs data where
  below : data < base
  len : ∀ b, f.act.locals "a0" = some b → b < base
  ptr : ∀ b, f.act.locals "a1" = some b → b < base

variable {w : World} {f g : Store} {k r : Cde.Scalar} {xs : Array k.denote}
    {data base j b n al d : Nat} {v u : LocalVar} {x : Int}

theorem Mutable.borrow (h : Mutable f 0 k xs data) (ok : MInv f.mem) :
    Borrowed f k xs data f.mem.next := by
  obtain ⟨_,⟨lb, lname, _, read⟩,⟨pb, blk, pname, _, ptr, _⟩,_,_,buf,_⟩ := h.input
  obtain ⟨_, len, _⟩ := cellAt_of_cellVal read
  refine ⟨h,ok.lt_next buf,?_,?_⟩
  · intro b hb
    rw [show b = lb from Option.some.inj (hb.symm.trans lname)]
    exact ok.lt_next len
  · intro b hb
    rw [show b = pb from Option.some.inj (hb.symm.trans pname)]
    exact ok.lt_next ptr

theorem Borrowed.frame (h : Borrowed f k xs data base) (body : g.act.body = f.act.body)
    (len : g.act.locals "a0" = f.act.locals "a0") (ptr : g.act.locals "a1" = f.act.locals "a1")
    (same : ∀ b, b < base → g.mem.blocks b = f.mem.blocks b) : Borrowed g k xs data base := by
  obtain ⟨fit,⟨lb, name, decl, read⟩,⟨pb, blk, name', decl', block, more⟩,size,arr,buf,rest⟩ := h.input
  refine ⟨⟨⟨fit,⟨lb,len.trans name,?_,?_⟩,⟨pb,blk,ptr.trans name',?_,
    (same pb (h.ptr pb name')).trans block,more⟩,
    size,arr,(same data h.below).trans buf,rest⟩,
    fun eq => h.separateLen (len.symm.trans eq),fun eq => h.separatePtr (ptr.symm.trans eq)⟩,
    h.below,fun b hb => h.len b (len.symm.trans hb),fun b hb => h.ptr b (ptr.symm.trans hb)⟩
  · unfold Act.localVar; rw [body]; exact decl
  · unfold cellVal; rw [same lb (h.len lb name)]; exact read
  · unfold Act.localVar; rw [body]; exact decl'

theorem Borrowed.reserve (h : Borrowed f k xs data base) (le : base ≤ f.mem.next)
    (v : LocalVar) (r : Cde.Scalar) (len : "a0" ≠ v.name) (ptr : "a1" ≠ v.name) :
    Borrowed (Preservation.reserve f v r) k xs data base :=
  h.frame rfl (by simp [Preservation.reserve, Act.bind, len])
    (by simp [Preservation.reserve, Act.bind, ptr])
    (fun _ lt => alloc_blocks_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le lt le)))

theorem Borrowed.write (h : Borrowed f k xs data base) (le : base ≤ b) (n : Nat) (x : Int) :
    Borrowed (f.write b n x) k xs data base := by
  refine h.frame rfl rfl rfl ?_
  intro d lt
  rw [Store.write_mem]
  exact write_other (Nat.ne_of_lt (Nat.lt_of_lt_of_le lt le))

theorem Borrowed.release (h : Borrowed f k xs data base) (le : base ≤ b) :
    Borrowed (f.release [b]) k xs data base := by
  refine h.frame rfl rfl rfl ?_
  intro d lt
  exact freeAll_other (by simp [Nat.ne_of_lt (Nat.lt_of_lt_of_le lt le)]) _

theorem Borrowed.update {x : k.denote} {z : Nat} (h : Borrowed f k xs data base) (lt : j < xs.size)
    (rep : Represents k x z) :
    Borrowed (f.setElement data k j z) k (xs.set j x lt) data base :=
  ⟨h.toMutable.update lt rep,h.below,h.len,h.ptr⟩

theorem Slot.afterSet {z : Nat} (h : Slot w f v b n al) (ne : b ≠ data) :
    Slot w (f.setElement data k j z) v b n al := by
  obtain ⟨blk,hb,ok⟩ := h.cell
  exact { h with cell := ⟨blk,(write_other ne).trans hb,ok⟩ }

theorem Holds.afterSet {z : Nat} (h : Holds w f v b n al x) (ne : b ≠ data) :
    Holds w (f.setElement data k j z) v b n al x := by
  refine ⟨h.toSlot.afterSet ne, ?_⟩
  simp only [Store.setElement, cellVal, write_other ne]
  exact h.contents

end LeanGen.VerifiedCCde.Preservation
