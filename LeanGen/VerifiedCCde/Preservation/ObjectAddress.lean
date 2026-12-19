import LeanGen.VerifiedCCde.Preservation.Initializer

/-! Allocated C objects have the required alignment. An array address designates its first leaf after C array decay. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Cde (Ty)
variable {M : Session} {Γ : Atlas} {t : Ty} {d : Extent} {v : LocalVar} {f : Store} {s : Context}
    {ty leaf : QualType} {b n al width : Nat} {cs : Array Composite}

theorem alignment_ok (h : alignment ty s = .ok (al,s)) : frontAlign s.composites ty = some al := by
  unfold alignment at h
  obtain ⟨_,_,first,rest⟩ := bind_ok h
  cases first
  cases eq : LeanCFrontend.Check.alignOfTy .x86_64_linux (program #[] s.composites) ty.ty with
  | none => rw [eq] at rest; cases rest
  | some => rw [eq] at rest; cases rest; exact eq

theorem Flat.align (h : Flat ty leaf n) : frontAlign cs ty = frontAlign cs leaf := by
  cases h with
  | one => rfl
  | many l => cases l <;> rfl

theorem Schema.alignment (shape : Schema Γ t ty d) (le : List.IsPrefix s.composites.toList Γ.layouts.toList)
    (h : VerifiedCCde.alignment ty s = .ok (al,s)) : d.align = al := by
  have get := alignment_ok h
  rw [shape.flat.align] at get
  exact Option.some.inj (shape.align.symm.trans (shape.leaf.align_lookup le get))

theorem NaturalAlign.localAlign (natural : NaturalAlign v.align) {target : LeanCFrontend.Target} :
    v.align ∣ VerifiedCC.C.localAlign target cs v := by
  unfold VerifiedCC.C.localAlign
  split
  · split
    · have le : v.align ≤ 16 := by unfold NaturalAlign at natural; omega
      rw [Nat.max_eq_right le]
      rcases natural with eq|eq|eq|eq <;> rw [eq] <;> decide
    · exact Nat.dvd_refl _
  · exact Nat.dvd_refl _

theorem Schema.space (shape : Schema Γ t v.type d) (slot : Resident M.world f v b)
    (unit : M.world.program.comps f.act.unit = Γ.layouts) (eq : d.align = v.align) :
    Space f b 0 d.size d.align := by
  obtain ⟨_,size,blk,found,ok⟩ := slot.bytes
  rw [show M.world.program.target = .x86_64_linux from M.lp,unit,shape.size] at size
  cases size
  have div : d.align ∣ localAlign M.world.program.target (M.world.program.comps f.act.unit) v := by
    rw [eq]
    exact NaturalAlign.localAlign (eq ▸ shape.natural)
  obtain ⟨pos,live,kind,le,dvd,_,vol⟩ := ok
  exact ⟨_,found,by rw [Nat.zero_add]; exact ⟨pos,live,kind,le,Nat.dvd_trans div dvd,shape.natural.pos,vol⟩,
    Nat.dvd_zero _,trivial⟩

theorem prog_comps (L : Linked) (u : Nat) : (L.prog u).composites = L.comps u := by
  unfold Linked.prog Linked.comps
  cases L.units[u]? <;> rfl

theorem Leaf.decay {w : World} {act : Act} (lp : LP64 w) (h : Leaf leaf)
    (arr : v.type = qual (.array leaf (.fixed n)))
    (size : objSize .x86_64_linux (w.program.comps act.unit) leaf.ty = some width)
    (align : objAlign .x86_64_linux (w.program.comps act.unit) leaf.ty = some al) (m : Mem) :
    decayExtent w.program act m (varExpr v) = (n*width,al) := by
  unfold decayExtent
  rw [show w.program.target = .x86_64_linux from lp]
  cases h <;> simp only [varExpr,lval,derefAddr,Expr.ty,Expr.node,arr,qual,ptr,
    QualType.ty,QualType.quals,runtimeArray,lenRuntime,Bool.false_or,ite_false,Bool.false_eq_true,
    arrayExtent,rowSize,rowAlign,prog_comps] at size align ⊢
  all_goals simp [size,align]

theorem Schema.address (shape : Schema Γ t v.type d) (unit : M.layouts = Γ.layouts)
    (eq : d.align = v.align) :
    LocalAddress M v ⟨b,0,d.leaf⟩ (objectAddress (varExpr v)) := by
  intro f same slot
  have found : M.world.program.comps f.act.unit = Γ.layouts := by rw [same]; exact unit
  have area := shape.space (M := M) slot found eq
  have flat := shape.flat
  have leaf := shape.leaf
  have size := shape.width
  have align := shape.align
  rw [shape.bytes] at area
  generalize d.leaf = ty at flat leaf size align ⊢
  generalize d.count = n at flat area
  generalize eqty : v.type = vt at flat
  cases flat with
  | one =>
    rw [← eqty] at leaf ⊢
    rw [Leaf.address (a := varExpr v) leaf]
    exact LocalAddress.variable leaf.plain f same slot
  | many =>
    have plain : v.type.quals.volatile = false := by rw [eqty]; rfl
    have name := PlainName.localVar (X := ⟨M.world.program,f.act⟩) slot.declared plain
    unfold objectAddress
    rw [show (varExpr v).ty = _ from eqty]
    refine (slot.designates plain).decay name eqty leaf.plain ?_ area
    rw [← found] at size align
    exact leaf.decay M.lp eqty size align

end LeanGen.VerifiedCCde.Preservation
