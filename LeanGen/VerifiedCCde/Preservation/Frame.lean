import LeanGen.VerifiedCCde.Preservation.Bounds

/-! An expression may initialize later temporaries. Earlier variables and
caller blocks remain readable when evaluating the expression left on the C tree. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

/-- Parameter names and the initial segment of the numbered locals. -/
def PriorName (n : Nat) (name : String) : Prop :=
  (∃ i : Nat, name = s!"a{i}") ∨ ∃ i : Nat, i < n ∧ name = s!"v{i}"

/-- Blocks below `base` belong to the caller. The other protected blocks
are those reachable by the previously declared names in this activation. -/
def Protected (base n : Nat) (f : Store) (b : Nat) : Prop :=
  b < base ∨ ∃ id, PriorName n id ∧ f.act.locals id = some b

structure Keeps (base n : Nat) (f g : Store) : Prop where
  body : g.act.body = f.act.body
  unit : g.act.unit = f.act.unit
  names : ∀ id, PriorName n id → g.act.locals id = f.act.locals id
  blocks : ∀ b, Protected base n f b → g.mem.blocks b = f.mem.blocks b

variable {base n m i j b al : Nat} {f g h : Store} {id : String}
    {w : World} {v : LocalVar} {k : Cde.Scalar} {x : k.denote} {xs : Array k.denote}

theorem PriorName.mono (old : PriorName n id) (le : n ≤ m) : PriorName m id := by
  rcases old with p | ⟨i, lt, rfl⟩
  · exact .inl p
  · exact .inr ⟨i, Nat.lt_of_lt_of_le lt le, rfl⟩

theorem Protected.mono (p : Protected base n f b) (le : n ≤ m) : Protected base m f b := by
  rcases p with lt | ⟨id, old, bound⟩
  · exact .inl lt
  · exact .inr ⟨id, old.mono le, bound⟩

theorem Keeps.refl (base n : Nat) (f : Store) : Keeps base n f f :=
  ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Keeps.restrict (keep : Keeps base m f g) (le : n ≤ m) : Keeps base n f g :=
  ⟨keep.body,keep.unit, fun _ old => keep.names _ (old.mono le), fun _ p => keep.blocks _ (p.mono le)⟩

theorem Keeps.trans (left : Keeps base n f g) (right : Keeps base n g h) : Keeps base n f h := by
  refine ⟨right.body.trans left.body,right.unit.trans left.unit, fun _ a => (right.names _ a).trans (left.names _ a), ?_⟩
  intro b p
  refine Eq.trans (right.blocks b ?_) (left.blocks b p)
  rcases p with lt | ⟨id, old, bound⟩
  · exact .inl lt
  · exact .inr ⟨id, old, (left.names _ old).trans bound⟩

theorem Keeps.write {z : Int} (fresh : ¬Protected base n f b) :
    Keeps base n f (f.write b m z) := by
  refine ⟨rfl, rfl, fun _ _ => rfl, ?_⟩
  intro d p
  have ne : d ≠ b := by rintro rfl; exact fresh p
  simp only [Store.write, storeMem]
  split <;> simp [Mem.update, ne]

theorem Keeps.cell {z : Int} (keep : Keeps base n f g) (old : PriorName n v.name)
    (value : Holds w f v b m al z) : Holds w g v b m al z := by
  have eq := keep.blocks b (.inr ⟨v.name, old, value.bound⟩)
  have read : cellVal g.mem b m false al = some z := by
    unfold cellVal
    rw [eq]
    exact value.contents
  refine ⟨⟨(keep.names _ old).trans value.bound, ?_, value.kind, value.plain, value.access,
    cellAt_of_cellVal read⟩, read⟩
  unfold Act.localVar
  rw [keep.body]
  exact value.declared

theorem Keeps.input (keep : Keeps base n f g) (h : Input f i k x) : Input g i k x := by
  obtain ⟨b, name, decl, read⟩ := h
  have early : PriorName n (scalarAt i k).name := .inl ⟨i, rfl⟩
  refine ⟨b, (keep.names _ early).trans name, ?_, ?_⟩
  · unfold Act.localVar; rw [keep.body]; exact decl
  · unfold cellVal; rw [keep.blocks b (.inr ⟨_, early, name⟩)]; exact read

theorem Keeps.pointer (keep : Keeps base n f g) (h : PointerInput f i k b) :
    PointerInput g i k b := by
  obtain ⟨p, blk, name, decl, block, rest⟩ := h
  have early : PriorName n (arrayVar i k).name := .inl ⟨i, rfl⟩
  refine ⟨p, blk, (keep.names _ early).trans name, ?_,
    (keep.blocks p (.inr ⟨_, early, name⟩)).trans block, rest⟩
  unfold Act.localVar; rw [keep.body]; exact decl

theorem Keeps.buffer (keep : Keeps base n f g) (bound : b < base) (h : Buffer f.mem b k xs) :
    Buffer g.mem b k xs := by
  obtain ⟨fit, blk, block, rest⟩ := h
  exact ⟨fit, blk, (keep.blocks b (.inl bound)).trans block, rest⟩

end LeanGen.VerifiedCCde.Preservation
