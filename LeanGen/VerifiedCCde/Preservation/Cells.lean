import LeanGen.VerifiedCCde.Preservation.Statements

/-! Addressable integer locals. Both a Cde reference and an immutable temporary
are represented by an unsigned C cell. Size arguments use the same representation. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

def Store.write (f : Store) (b n : Nat) (x : Int) : Store :=
  { f with mem := storeMem f.mem b n x }

/-- Lookup and storage for a generated scalar declaration, independently of its contents. -/
structure Slot (w : World) (f : Store) (v : LocalVar) (b n al : Nat) : Prop where
  bound : f.act.locals v.name = some b
  declared : f.act.localVar v.name = some v
  kind : intTy v.type = true
  plain : v.type.quals.volatile = false
  access : accessOf w.program.target v.type = some (.int n false, al)
  cell : CellAt f.mem b n al

structure Holds (w : World) (f : Store) (v : LocalVar) (b n al : Nat) (x : Int) : Prop
    extends Slot w f v b n al where
  contents : cellVal f.mem b n false al = some x

variable {w : World} {f : Store} {v : LocalVar} {b n al d m : Nat} {x y : Int}

theorem Slot.nonvolatile (h : Slot w f v b n al) :
    declVol ⟨w.program, f.act⟩ (.local v.name) = false := by
  simp [declVol, h.declared, h.plain]

theorem Holds.read (h : Holds w f v b n al x) :
    pureVal ⟨w.program, f.act⟩ f.mem (VerifiedCCde.read (varExpr v)) = some x := by
  unfold VerifiedCCde.read varExpr lval value
  rw [pureVal]
  exact (readVal_eq h.kind h.nonvolatile h.bound h.access).trans h.contents

theorem Slot.written (h : Slot w f v b n al) (z : Int) :
    Holds w (f.write b n z) v b n al (wrapInt false n z) :=
  ⟨{ h with cell := cellAt_storeMem h.cell }, cellVal_storeMem' h.cell z⟩

theorem Slot.frame (h : Slot w f v b n al) (ne : b ≠ d) :
    Slot w (f.write d m y) v b n al :=
  { h with cell := cellAt_storeMem_ne ne h.cell }

theorem Holds.frame (h : Holds w f v b n al x) (ne : b ≠ d) :
    Holds w (f.write d m y) v b n al x :=
  ⟨h.toSlot.frame ne, (cellVal_storeMem_ne ne).trans h.contents⟩

theorem wrap_unsigned {i : Nat} (h : i < 2 ^ (8 * n)) : wrapInt false n (i : Int) = i := by
  simp [wrapInt, Int.emod_eq_of_lt (by omega : (0 : Int) ≤ i)
    (by exact_mod_cast h : (i : Int) < 2 ^ (8 * n))]

end LeanGen.VerifiedCCde.Preservation
