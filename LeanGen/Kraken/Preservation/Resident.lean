import LeanGen.Kraken.Preservation.Address

/-! Local arrays, lvalue paths and noninterference of disjoint writes. -/

set_option autoImplicit false
namespace LeanGen.AArch64
namespace Preservation

open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)
open AArch64Cde (kernelOperations operand expressionAction statementAction resultAction)

variable {env : Dim.Env} {R S : Relation env} {g : World} {s u z : BuildState} {w : Words}
    {σ : Region} {t : Ty} {d : MachineData}

variable {st : σ.denoteIn env} {w' : Words} {off n : Nat} {x : t.denoteIn env}
    {dim : Dim} {xs : (Ty.array dim t).denoteIn env}

structure Resident (env : Dim.Env) (g : World) (w : Words)
    (t : Ty) (x : t.denoteIn env) (off : Nat) : Prop where
  base : Cde.IsBase t
  aligned : off % (leafType t).bytes = 0
  fits : Fits g.c off (extent env t)
  owned : ∀ i, i < extent env t → g.mutableWord ((off+i)/8)
  stored : Stored env g w t x off

theorem child_end (i : Fin (dim.eval env)) :
    i.val * extent env t + extent env t ≤ extent env (.array dim t) := by
  rw [extent_array, ← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ i.isLt

theorem Resident.child (h : Resident env g w (.array dim t) xs off) (i : Fin (dim.eval env)) :
    Resident env g w t xs[i] (off + i.val * extent env t) := by
  have bound := child_end (t := t) i
  refine ⟨h.base.element, ?_, by have := h.fits; unfold Fits at *; omega, ?_, h.stored i⟩
  · rw [extent, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
    exact h.aligned
  · intro j lt
    rw [Nat.add_assoc]
    exact h.owned _ (by omega)

theorem Resident.fields {name : String} {u : Ty} {v : (Ty.member name t u).denoteIn env}
    (h : Resident env g w (.member name t u) v off) :
    Resident env g w t v.1 off ∧
    Resident env g w u v.2 (off + t.recordWords * 8) := by
  have align : off % 8 = 0 := h.aligned
  have fits := h.fits
  have owned := h.owned
  rw [extent_member] at fits owned
  cases h.base with
  | member a b l r =>
    have := inline_extent env a
    have := inline_extent env b
    refine ⟨⟨l, ?_, ?_, fun i lt => owned i (by omega), h.stored.1⟩,
      ⟨r, ?_, ?_, ?_, h.stored.2⟩⟩
    · rcases leaf_width l with e|e|e|e <;> rw [e] <;> omega
    · unfold Fits at *; omega
    · rcases leaf_width r with e|e|e|e <;> rw [e] <;> omega
    · unfold Fits at *; omega
    · intro i lt
      rw [Nat.add_assoc]
      exact owned _ (by omega)

theorem Resident.kept (h : Resident env g w t x off) (ctx : Scope g R s)
    (keep : Kept s w w') : Resident env g w' t x off :=
  ⟨h.base, h.aligned, h.fits, h.owned,
    h.stored.stable h.base (fun i hi => keep _ (ctx.allocated (h.owned i hi)))⟩

theorem Stored.disjoint {pos len : Nat} (h : Stored env g w t x off) (base : Cde.IsBase t)
    (outside : Outside w w' pos len) (sep : off + extent env t ≤ pos ∨ pos+len ≤ off) :
    Stored env g w' t x off := by
  induction base generalizing off with
  | @array d t _ ih =>
    rw [Stored]
    intro i
    exact ih (h i) (by have := child_end (t := t) i; omega)
  | recordEnd => trivial
  | member a b _ _ ih jh =>
    rw [extent_member] at sep
    have := inline_extent env a
    have := inline_extent env b
    exact ⟨ih h.1 (by omega), jh h.2 (by omega)⟩
  | _ =>
    obtain ⟨raw, rep, enc⟩ := h
    refine ⟨raw, rep, ?_⟩
    simp only [extent, cellCount, leafType, Nat.one_mul] at sep
    unfold Encoded
    rw [outside _ _ sep]
    exact enc

theorem Stored.update (h : Stored env g w (.array dim t) xs off) (base : Cde.IsBase t)
    (i : Fin (dim.eval env)) (write : Stored env g w' t x (off + i.val * extent env t))
    (other : Outside w w' (off + i.val * extent env t) (extent env t)) :
    Stored env g w' (.array dim t) (xs.set i x) off := by
  rw [Stored]
  intro j
  change Stored env g w' t (xs.set i.val x)[j.val] _
  rw [Vector.getElem_set]
  split
  · rename_i eq
    rw [← eq]
    exact write
  · rename_i ne
    apply (h j).disjoint base other
    rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · have h := Nat.mul_le_mul_right (extent env t) lt
      rw [Nat.succ_mul] at h
      omega
    · have h := Nat.mul_le_mul_right (extent env t) gt
      rw [Nat.succ_mul] at h
      omega

theorem Fits.separated {c : Activation} {a b i j : Nat}
    (_left : Fits c a i) (right : Fits c b j) (order : rank a + i ≤ rank b) :
    a + i ≤ b ∨ b + j ≤ a := by
  have := c.space
  unfold Fits bufferStart at _left right
  unfold rank bufferStart at order
  split at order <;> split at order <;> omega

theorem Active.above {pos len : Nat} (h : Active env g w σ st) (outside : Outside w w' pos len)
    (space : Fits g.c pos len) (above : highWater env g σ ≤ rank pos) : Active env g w' σ st := by
  induction σ using depth.induct with
  | case1 => contradiction
  | case2 => trivial
  | case3 cell parent ih =>
    obtain ⟨prior, val, order, align, fits, owned, live, base, size⟩ := h
    rw [highWater] at above
    exact ⟨ih prior (by omega), val.disjoint base outside (fits.separated space above), order, align, fits, owned, live, base, size⟩

theorem Active.bound (h : Active env g w σ st) (ctx : Scope g R s) :
    highWater env g σ ≤ 2^64 + s.size := by
  cases σ with
  | root => contradiction
  | closed => exact Nat.zero_le _
  | «local» t r =>
    obtain ⟨_, _, _, _, fits, owned, _, _, positive⟩ := h
    have align := ctx.aligned
    have sz := g.c.space
    have ext := g.c.borrow.fits
    unfold Fits bufferStart at fits
    unfold bufferStart at positive
    rw [highWater,rank]
    unfold bufferStart
    split
    · have := ctx.allocated (owned (extent env t - 1) (by omega))
      omega
    · omega

def LocationPath.offset (p : LocationPath env σ t) (g : World) :=
  let a := p.address g.slots
  a.allocation + a.displacement

theorem LocationPath.element_offset (p : LocationPath env σ (.array dim t)) (i : Fin (dim.eval env)) :
    (p.element i).offset g = p.offset g + i.val * extent env t := by
  simp only [offset, address, Nat.add_assoc]

theorem LocationPath.rest_offset {u : Ty} {name : String}
    (p : LocationPath env σ (.member name t u)) :
    p.rest.offset g = p.offset g + t.recordWords * 8 := by
  simp only [offset, address, Nat.add_assoc]

theorem LocationPath.resident (p : LocationPath env σ t) (h : Active env g w σ st) :
    Resident env g w t (p.location.get st) (p.offset g) ∧
      rank (p.offset g) + extent env t ≤ highWater env g σ := by
  induction p with
  | @here r t =>
    obtain ⟨_, stored, _, aligned, fits, owned, _, base, _⟩ := h
    simp only [offset, address, Nat.add_zero, highWater]
    refine ⟨⟨base, ?_, fits, owned, stored⟩, Nat.le_refl _⟩
    rcases leaf_width base with e|e|e|e <;> rw [e] <;> omega
  | outer p ih =>
    obtain ⟨parent, _, order, _⟩ := h
    obtain ⟨res, le⟩ := ih parent
    exact ⟨res, Nat.le_trans le (Nat.le_trans order (Nat.le_add_right ..))⟩
  | @element r n t p i ih =>
    obtain ⟨res, le⟩ := ih h
    rw [element_offset]
    have := child_end (t := t) i
    rw [(res.fits.add (i := i.val * extent env t) (by omega)).2]
    exact ⟨res.child i, by omega⟩
  | @first r name t u p ih =>
    obtain ⟨res, le⟩ := ih h
    cases res.base with
    | member a _ _ _ =>
      rw [extent_member] at le
      have := inline_extent env a
      exact ⟨res.fields.1, show rank (p.offset g) + extent env t ≤ _ by omega⟩
  | @rest r name t u p ih =>
    obtain ⟨res, le⟩ := ih h
    rw [rest_offset]
    have room : t.recordWords * 8 ≤ extent env (.member name t u) := by rw [extent_member]; omega
    rw [(res.fits.add room).2]
    cases res.base with
    | member _ b _ _ =>
      rw [extent_member] at le
      have := inline_extent env b
      exact ⟨res.fields.2, by omega⟩

theorem LocationPath.physical (p : LocationPath env σ t) (h : Active env g w σ st) :
    let a := p.address g.slots
    g.c.address a.allocation + a.displacement.toUInt64 =
      g.c.address (p.offset g) := by
  induction p with
  | here =>
    simp [offset, address, show Nat.toUInt64 0 = 0 by rfl]
  | outer p ih => exact ih h.1
  | first _ ih => exact ih h
  | @rest r name t u p ih =>
    have room : t.recordWords * 8 ≤ extent env (.member name t u) := by rw [extent_member]; omega
    rw [rest_offset, ((p.resident h).1.fits.add room).1, ← ih h]
    simp only [address, Nat.toUInt64, UInt64.ofNat_add, UInt64.add_assoc]
  | @element r n t p i ih =>
    have := child_end (t := t) i
    rw [element_offset, ((p.resident h).1.fits.add (by omega)).1, ← ih h]
    simp only [address, Nat.toUInt64,
      UInt64.ofNat_add, UInt64.add_assoc]


theorem LocationPath.replace (p : LocationPath env σ t) (h : Active env g w σ st)
    (write : Stored env g w' t x (p.offset g))
    (other : Outside w w' (p.offset g) (extent env t)) :
    Active env g w' σ (p.location.set x st) := by
  induction p with
  | @here r t =>
    obtain ⟨parent, _, order, align, fits, owned, live, base, size⟩ := h
    simp only [offset, address, Nat.add_zero] at write other
    exact ⟨parent.above other fits order, write, order, align, fits, owned, live, base, size⟩
  | outer p ih =>
    obtain ⟨parent, stored, order, align, fits, owned, live, base, size⟩ := h
    obtain ⟨res,le⟩ := p.resident parent
    exact ⟨ih parent write other, stored.disjoint base other (Or.symm (res.fits.separated fits (Nat.le_trans le order))),
      order, align, fits, owned, live, base, size⟩
  | @element r n t p i ih =>
    rw [element_offset] at write other
    have res := (p.resident h).1
    refine ih h (res.stored.update res.base.element i write other) ?_
    intro k len disjoint
    exact other k len (by have := child_end (t := t) i; omega)
  | @first r name t u p ih =>
    change Stored _ _ _ _ _ (p.offset g) at write
    change Outside _ _ (p.offset g) _ at other
    have res := (p.resident h).1
    cases res.base with
    | member a _ _ b =>
      have := inline_extent env a
      refine ih h ⟨write, res.stored.2.disjoint b other (.inr (by omega))⟩ ?_
      intro k len disjoint
      rw [extent_member] at disjoint
      exact other k len (by omega)
  | @rest r name t u p ih =>
    rw [rest_offset] at write other
    have res := (p.resident h).1
    cases res.base with
    | member a b l _ =>
      have := inline_extent env a
      have := inline_extent env b
      refine ih h ⟨res.stored.1.disjoint l other (.inl (by omega)), write⟩ ?_
      intro k len disjoint
      rw [extent_member] at disjoint
      exact other k len (by omega)

theorem byValue_layout [h : Cde.ByValue t] :
    extent env t = (nativeType t).bytes ∧ leafType t = nativeType t := by
  cases h <;> simp only [extent, cellCount, Nat.one_mul, leafType, and_self]

theorem stored_value [h : Cde.ByValue t] :
    Stored env g w t x off ↔ ∃ v, Raw env g t x v ∧ Encoded w off (nativeType t).bytes v := by
  cases h <;> exact Iff.rfl

theorem Raw.base {raw : UInt64} [h : Cde.ByValue t] (rep : Raw env g t x raw) : Cde.IsBase t := by
  cases h with
  | ptr => exact .ptr rep.1
  | _ => infer_instance


end Preservation
end LeanGen.AArch64
