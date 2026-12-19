import LeanGen.VerifiedCCde.Preservation.Locals

/-! Block allocation for scalar Cde locals. The only resource premise is the
placement of the fresh C object in the finite address space. The initializer
and subsequent writes are proved separately. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

def reserve (f : Store) (v : LocalVar) (k : Cde.Scalar) : Store :=
  { f with act := f.act.bind v.name f.mem.next
           mem := (f.mem.alloc (bytes k) (bytes k) [] (.object true)
             (regLike := regLikeIn f.act.body v)).1 }

def Room (f : Store) (v : LocalVar) (k : Cde.Scalar) : Prop :=
  ∃ placement, (reserve f v k).mem.Consistent placement

structure ScalarLocal (f : Store) (v : LocalVar) (k : Cde.Scalar) : Prop where
  declared : f.act.localVar v.name = some v
  type : v.type = scalar k
  alignment : v.align = bytes k

variable {w : World} {f : Store} {v u : LocalVar} {k : Cde.Scalar} {b n al : Nat} {x : Int}

theorem ScalarLocal.allocate (target : LP64 w) (h : ScalarLocal f v k)
    (room : Room f v k) {names : List String} {a : Act} {m : Mem} {bs : List Nat}
    (tail : AllocLocals w.program (reserve f v k).act (reserve f v k).mem names a m bs) :
    AllocLocals w.program f.act f.mem (v.name :: names) a m (f.mem.next :: bs) := by
  have size : objSize w.program.target (w.program.comps f.act.unit) v.type.ty = some (bytes k) := by
    rw [h.type, show w.program.target = .x86_64_linux from target]
    cases k with
    | int i => cases i <;> rfl
    | _ => rfl
  have align : localAlign w.program.target (w.program.comps f.act.unit) v = bytes k := by
    rw [localAlign, h.type, h.alignment]
    cases k with
    | int i => cases i <;> rfl
    | _ => rfl
  have vol : volRanges w.program.target (w.program.comps f.act.unit) (bytes k) v.type = [] := by
    rw [h.type, show w.program.target = .x86_64_linux from target]
    cases k with
    | int i => cases i <;> rfl
    | _ => rfl
  have kind : localKind v.type = .object true := by
    rw [h.type]
    cases k with
    | int i => cases i <;> rfl
    | _ => rfl
  refine AllocLocals.cons h.declared size ?_ ?_ <;> rw [align, vol, kind]
  · exact room
  · exact tail

theorem ScalarLocal.slot (target : LP64 w) (h : ScalarLocal f v k) :
    Slot w (reserve f v k) v f.mem.next (bytes k) (bytes k) := by
  refine ⟨?_, h.declared, ?_, ?_, ?_, ?_⟩
  · simp [reserve, Act.bind]
  · rw [h.type]; exact (scalar_plain k).1
  · rw [h.type]; exact (scalar_plain k).2
  · rw [h.type]; exact scalar_access target k
  · exact cellAt_alloc (bytes_pos k) (Nat.le_refl _) (Nat.dvd_refl _) (bytes_pos k)

theorem Slot.reserveOther (h : Slot w f u b n al) (ne : u.name ≠ v.name) (old : b < f.mem.next) :
    Slot w (reserve f v k) u b n al := by
  refine ⟨?_, h.declared, h.kind, h.plain, h.access, ?_⟩
  · simp [reserve, Act.bind, ne, h.bound]
  · obtain ⟨blk, block, ok⟩ := h.cell
    exact ⟨blk, (alloc_blocks_ne (Nat.ne_of_lt old)).trans block, ok⟩

theorem Holds.reserveOther (h : Holds w f u b n al x) (ne : u.name ≠ v.name) (old : b < f.mem.next) :
    Holds w (reserve f v k) u b n al x :=
  ⟨h.toSlot.reserveOther ne old, (cellVal_alloc_ne (Nat.ne_of_lt old) _ _ _).trans h.contents⟩

theorem Slot.writeAny (h : Slot w f u b n al) {d len : Nat} {z : Int} :
    Slot w (f.write d len z) u b n al := by
  by_cases ne : b = d
  · subst d
    refine { h with cell := ?_ }
    obtain ⟨blk, block, ok⟩ := h.cell
    unfold Store.write
    simp only [CellAt, storeMem, block, Mem.update, ↓reduceIte]
    exact ⟨_, rfl, ok⟩
  · exact h.frame ne

theorem freeAll_other {bs : List Nat} (old : b ∉ bs) (m : Mem) :
    (m.freeAll bs).blocks b = m.blocks b := by
  revert m
  induction bs with
  | nil => exact fun _ => rfl
  | cons d bs ih =>
    simp only [List.mem_cons, not_or] at old
    intro m
    rw [Mem.freeAll]
    split <;> rw [ih old.2]
    · simp [Mem.free, Mem.update, old.1]
theorem Slot.releaseOther {bs : List Nat} (h : Slot w f u b n al) (old : b ∉ bs) :
    Slot w (f.release bs) u b n al := by
  refine { h with cell := ?_ }
  obtain ⟨blk, block, ok⟩ := h.cell
  exact ⟨blk,(freeAll_other old f.mem).trans block,ok⟩

end LeanGen.VerifiedCCde.Preservation
