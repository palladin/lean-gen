import LeanGen.VerifiedCCde.Preservation.ReadParameters

/-! A fresh C activation supplies all formal Cde bindings, including raw floating bits and slices with nonzero offsets. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Cde (Dim)
variable {env : Dim.Env} {w : World} {s t : Context} {R S : Relation env}
    {as : List Argument} {args : List Native.Actual} {m : Mem} {root : Store}
    {P : Assertion} {base : Nat} {storage : StorageRel env}

theorem Formals.callee (h : Formals env R s args S t) (lp : LP64 w)
    (packet : Packet m args as)
    (stored : Stored root s.params.size as) (known : Knows root s.params.size as)
    (keep : ∀ f, P f → Keeps base 0 root f)
    (below : ∀ b blk, m.blocks b = some blk → b < base ∧ root.mem.blocks b = some blk)
    (old : Bindings w base P s storage R) (dims : Dimensions w base P s env) :
    Bindings w base P t storage S ∧ Dimensions w base P t env := by
  induction h generalizing as with
  | nil => exact ⟨old,dims⟩
  | @scalar R S s t k x rest next ih =>
    cases packet with
    | @scalar _ _ n _ _ rep tail =>
      let e := read (varExpr (scalarAt s.params.size k))
      have val : ∀ f, P f → Durable base s (scalarAtExpr w k e) f x := by
        intro f pre g same
        have read := stored.read lp known ((keep f pre).trans (same.restrict (Nat.zero_le _)))
        refine ⟨BitVec.ofNat k.width n,⟨rfl,?_⟩,?_⟩
        · rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt rep.1]; exact read
        · rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt rep.1]; exact rep.2
      refine ih tail ?_ ?_ (Bindings.advance (old.bind (ty := .scalar k) (ρ := .empty) x e val)
        (Nat.le_refl _)) (dims.advance ⟨rfl,Nat.le_refl _,rfl⟩)
      · simp only [pushParam,Array.size_push]; exact stored.tail
      · simp only [pushParam,Array.size_push]; exact known.tail
  | @array R S s t k xs rest size next ih =>
    cases packet with
    | @array _ _ data off _ _ fit elements tail =>
      let n := Dim.param s.dimensions.size
      let v := formal (pushParam s (formal s word 8)) (ptr (VerifiedCCde.scalar k)) 8
      let e := read (varExpr v)
      have pos : v = arrayVar (s.params.size+1) k := by
        simp only [v,formal,pushParam,Array.size_push]
        rfl
      have val : ∀ f, P f → Durable base s
          (fun g => Slice w k (n.eval env) g e) f (xs.toVector.cast size) := by
        intro f pre g same
        have kept := (keep f pre).trans (same.restrict (Nat.zero_le _))
        have arr : SliceCells g.mem data off k xs := elements.move (g := g) (by
          intro b blk hb
          obtain ⟨lt,present⟩ := below _ _ hb
          exact (kept.blocks b (.inl lt)).trans present)
        apply arr.slice _ size
        unfold e
        rw [pos]
        refine ⟨rfl,stored.tail.read lp known.tail kept,?_⟩
        intro _ _ _ _ _ eq
        simp [read,VerifiedCCde.value,varExpr,lval,ptrObj] at eq
      refine ih tail ?_ ?_ (Bindings.advance (t := pushArray s k)
        (old.bind (ty := .array n (.scalar k)) (ρ := .empty)
          (xs.toVector.cast size) e val) (Nat.le_refl _)) ?_
      · simp only [pushArray,pushParam,Array.size_push]; exact stored.tail.tail
      · simp only [pushArray,pushParam,Array.size_push]; exact known.tail.tail
      · intro i d found f pre g same
        change (s.dimensions.push (read (varExpr (formal s word 8))))[i]? = some d at found
        rw [Array.getElem?_push] at found
        split at found
        · rename_i eq
          subst i
          cases found
          rw [← size]
          exact ⟨rfl,stored.read lp known ((keep f pre).trans (same.restrict (Nat.zero_le _))),fit⟩
        · exact dims i d found f pre g same

end LeanGen.VerifiedCCde.Preservation
