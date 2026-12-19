import LeanGen.VerifiedCCde.Preservation.MemberStep
import LeanGen.VerifiedCCde.Preservation.Material

/-! Relate C addresses and the lvalues they designate. Taking an address and
immediately dereferencing it cancels in the builder. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

structure Place where
  b : Nat
  off : Nat
  ty : QualType

abbrev Place.atOffset (p : Place) (delta : Nat) (ty : QualType) : Place :=
  ⟨p.b, p.off + delta, ty⟩

abbrev Place.ptr (p : Place) : Ptr := .blk p.b p.off

structure Designates (w : World) (f : Store) (a : Expr) (p : Place) : Prop where
  type : a.ty = p.ty
  cat : a.cat = .lvalue
  shape : Designator (.src a)
  named : Nonvolatile ⟨w.program,f.act⟩ a
  val : Settles ⟨w.program,f.act⟩ f.mem (isLocation p.ptr) (.src a)

structure Points (w : World) (f : Store) (a : Expr) (p : Place) : Prop where
  type : a.ty = ptr p.ty
  val : Settles ⟨w.program,f.act⟩ f.mem (isValue (.ptr p.ptr)) (.src a)
  plain : PlainPointer ⟨w.program,f.act⟩ a
  dest : ∃ d, deref a = .ok d ∧ Designates w f d p

variable {w : World} {f : Store} {a i d : Expr} {p : Place} {ty : QualType}
    {b off j n : Nat} {X : Ctx} {k : Cde.Scalar}

theorem Designates.access (h : Designates w f a p) {c : Chunk} {al : Nat}
    (ty : DataType w p.ty c al) : Readable ⟨w.program,f.act⟩ a c al :=
  ⟨by rw [h.type]; exact ty.kind, by rw [h.type]; exact ty.plain,
    h.named,by rw [h.type]; exact ty.access⟩

theorem Points.scalar (h : Points w f a ⟨b,off,VerifiedCCde.scalar k⟩) :
    PointerValue w f a k b off := ⟨h.type,h.val,h.plain⟩

theorem Points.indirect (ta : a.ty = ptr p.ty)
    (val : Settles ⟨w.program,f.act⟩ f.mem (isValue (.ptr p.ptr)) (.src a))
    (plain : PlainPointer ⟨w.program,f.act⟩ a)
    (cancel : deref a = .ok (lval p.ty (.deref a false)))
    (name : Nonvolatile ⟨w.program,f.act⟩ (lval p.ty (.deref a false))) :
    Points w f a p :=
  ⟨ta,val,plain,_,cancel,rfl,rfl,.pointer ..,name,.deref _ val⟩

theorem Points.read (shape : Designator (.src d))
    (ta : d.ty = ptr p.ty)
    (val : Settles ⟨w.program,f.act⟩ f.mem (isValue (.ptr p.ptr)) (.src (VerifiedCCde.read d))) :
    Points w f (VerifiedCCde.read d) p := by
  refine indirect ta val ?_ ?_ ?_
  · intro acc _ _ _ _ eq
    cases shape <;> simp [VerifiedCCde.read, value, varExpr, lval, ptrObj] at eq
  · simp only [deref, VerifiedCCde.read, value, ta, ptr, qual]
    rfl
  · intro _ _ _ _ eq
    cases shape <;> simp [VerifiedCCde.read, value, varExpr, lval, namedObj, ptrObj] at eq

theorem Points.result (form : ResultExpr a) (ta : a.ty = ptr p.ty)
    (val : Settles ⟨w.program,f.act⟩ f.mem (isValue (.ptr p.ptr)) (.src a)) :
    Points w f a p := by
  cases form with
  | read v => exact .read (.named v) ta val
  | choice _ yes _ =>
    refine indirect ta val ?_ ?_ ?_
    · intro acc _ _ _ _ eq
      simp [conditional,value,ptrObj] at eq
    · change yes.ty = ptr p.ty at ta
      simp only [deref, conditional,value, ta, ptr,qual]
      rfl
    · intro _ _ _ _ eq
      simp [conditional,value,lval,namedObj,ptrObj] at eq

theorem Points.offset (h : Points w f a p) (index : SizeValue w f i j)
    (fit : InBounds f.mem p.b (p.off + j * n)) :
    Points w f (value a.ty (.ptrAdd a i n false)) (p.atOffset (j*n) p.ty) := by
  refine indirect h.type (.ptrAdd h.val index.val fit) ?_ ?_ ?_
  · intro acc t v q loc eq
    simp [value,ptrObj,pendAcc] at eq
    exact h.plain _ _ _ _ _ eq
  · simp only [deref,value,h.type,ptr,qual]
    rfl
  · intro t v q loc eq
    simp only [lval,value,namedObj] at eq
    exact h.plain _ _ _ _ _ eq

def PlainName (X : Ctx) (a : Expr) :=
  ∀ t v q loc, namedObj X a = some (t,v,q,loc) → t = a.ty ∧ v = false

theorem PlainName.named (h : PlainName X a) : Nonvolatile X a :=
  fun _ _ _ _ eq => (h _ _ _ _ eq).2

theorem PlainName.localVar {v : LocalVar} (decl : X.act.localVar v.name = some v)
    (plain : v.type.quals.volatile = false) : PlainName X (varExpr v) := by
  intro t z q l eq
  simp [varExpr,lval,namedObj,decl,plain] at eq
  exact ⟨eq.1.symm,eq.2.1⟩

theorem PlainName.field {mb : Member} {id j : Nat} (h : Nonvolatile X a)
    (decl : memberOf (X.L.comps X.act.unit) id j = some mb)
    (plain : mb.type.quals.volatile = false) :
    PlainName X (lval mb.type (.member a id j)) := by
  intro t z q l eq
  unfold memberOf at decl
  cases layout : (X.L.comps X.act.unit)[id]? <;> simp only [layout] at decl
  · contradiction
  cases parent : namedObj X a with
  | none => simp [lval,namedObj,parent] at eq
  | some obj =>
    obtain ⟨t',v',q',l'⟩ := obj
    have vol := h _ _ _ _ parent
    simp [lval,namedObj,parent,layout,decl,vol,plain] at eq
    exact ⟨eq.1.symm,eq.2.1⟩

theorem Designates.address (h : Designates w f a p) (name : PlainName ⟨w.program,f.act⟩ a)
    (plain : a.ty.quals.volatile = false)
    (direct : ∀ i c, a.node ≠ .deref i c) :
    Points w f (VerifiedCCde.address a) p := by
  refine ⟨congrArg ptr h.type,h.val.address,?_,a,rfl,h⟩
  intro acc t v q l eq
  let X : Ctx := ⟨w.program,f.act⟩
  have obj : subscriptObj X (natIdx acc)
      ((namedObj X a).map fun (t,v,picked,loc) =>
        (.mk (.array t (.fixed 1)) {} none,v,picked,loc)) = some (t,v,q,l) := by
    cases h.shape with
    | pointer => exact False.elim (direct _ _ rfl)
    | _ => exact eq
  cases ht : namedObj X a with
  | none => simp [ht,subscriptObj] at obj
  | some o =>
    obtain ⟨t',v',q',l'⟩ := o
    obtain ⟨rfl,rfl⟩ := name _ _ _ _ ht
    simp only [ht,Option.map_some,subscriptObj,plain,Bool.or_self] at obj
    split at obj
    · contradiction
    · cases obj; rfl

theorem Designates.decay {al : Nat} (h : Designates w f a p) (name : PlainName ⟨w.program,f.act⟩ a)
    (arr : a.ty = qual (.array ty (.fixed n))) (plain : ty.quals.volatile = false)
    (extent : ∀ mem, decayExtent w.program f.act mem a = (j,al))
    (within : ObjectAt f.mem p.b p.off j al (fun _ => True)) :
    Points w f (value (ptr ty) (.conv .arrayDecay a false false)) ⟨p.b,p.off,ty⟩ := by
  have ptrPlain : PlainPointer ⟨w.program,f.act⟩ (value (ptr ty) (.conv .arrayDecay a false false)) := by
    intro acc t v q l eq
    simp only [value,ptrObj,pendAcc] at eq
    cases ht : namedObj ⟨w.program,f.act⟩ a with
    | none => simp [ht,subscriptObj] at eq
    | some o =>
      obtain ⟨t',v',q',l'⟩ := o
      obtain ⟨ht',rfl⟩ := name _ _ _ _ ht
      rw [ht,ht',arr] at eq
      simp only [qual,subscriptObj,plain,Bool.or_self] at eq
      split at eq
      · contradiction
      · cases eq; rfl
  refine .indirect rfl (h.val.decay extent within) ptrPlain rfl ?_
  intro t v q l eq
  exact ptrPlain (some 0) _ _ _ _ eq

end LeanGen.VerifiedCCde.Preservation
