import LeanGen.VerifiedCCde.Preservation.StorageModel

/-! Load scalars, aliases and aggregates using their actual C designators. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Cde (Ty Dim Region ByValue)
abbrev MeaningOf (env : Dim.Env) (Γ : Atlas) (w : World) : StorageRel env :=
  interpretation w (objects env Γ w)

variable {env : Dim.Env} {Γ : Atlas} {w : World} {f : Store} {p : Place} {k : Cde.Scalar}
    {t : Ty} {x : t.denoteIn env} {n : Dim} {sz : Nat} {s : Context}
    {a d e : Expr} {v : Val} {ty : QualType} {c : Chunk} {al : Nat}

theorem DataType.eq {c' : Chunk} {al' : Nat} (h : DataType w ty c al)
    (other : DataType w ty c' al') : c = c' ∧ al = al' := by
  have eq := h.access.symm.trans other.access
  exact Prod.mk.inj (Option.some.inj eq)

theorem DataType.pointer (lp : LP64 w) (notFun : ∀ fn, ty.ty ≠ .function fn) :
    DataType w (ptr ty) .ptr 8 := by
  refine ⟨.inr ⟨_,rfl⟩,rfl,?_⟩
  rw [show w.program.target = .x86_64_linux from lp]
  cases ty with
  | mk t q ann =>
    cases t <;> first | rfl | exact False.elim (notFun _ rfl)

theorem leafSize_scalar (Γ : Atlas) (k : Cde.Scalar) :
    leafSize Γ.layouts (scalar k) = some (bytes k) := by
  cases k with
  | int i => cases i <;> rfl
  | _ => rfl

theorem Contents.target (lp : LP64 w) (h : Contents env Γ w f.mem t x p sz) :
    DataType w (ptr p.ty) .ptr 8 := by
  apply DataType.pointer lp
  intro fn eq
  cases h with
  | atom _ dt =>
    rcases dt.kind with ⟨_,ty⟩|⟨_,ty⟩ <;> rw [ty] at eq <;> contradiction
  | record ty => rw [ty] at eq; contradiction
  | array _ size =>
    unfold leafSize at size
    rw [eq,LeanCFrontend.Check.sizeOfTy] at size
    contradiction

theorem Image.read (h : Image env Γ w t x ty v) (eq : d.ty = ty)
    (shape : Designator (.src d))
    (val : Settles ⟨w.program,f.act⟩ f.mem (isValue v) (.src (VerifiedCCde.read d))) :
    MeaningOf env Γ w t f (VerifiedCCde.read d) x := by
  cases h with
  | @scalar k x z rep =>
    refine ⟨BitVec.ofNat k.width z,⟨eq,?_⟩,?_⟩
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt rep.1]; exact val
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt rep.1]; exact rep.2
  | index fits => exact ⟨eq,val,fits⟩
  | fin fits => exact ⟨eq,val,fits⟩
  | bool v => exact ⟨eq,val⟩
  | pointer h target => exact ⟨_,h,target,Points.read shape eq val⟩

theorem Image.byValue (h : Image env Γ w t x ty v) : ByValue t := by
  cases h <;> constructor

theorem load_value (h : ByValue t) (hd : deref a = .ok d) :
    load t a s = .ok (read d,s) := by
  cases h <;> simp only [load,hd] <;> rfl

theorem Contents.scalar {x : k.denote} (lp : LP64 w)
    (h : Contents env Γ w f.mem (.scalar k) x p sz) :
    ∃ z, Represents k x z ∧ Encoded f.mem p.b p.off (.int (bytes k) false) (bytes k) (.int z) := by
  cases h with
  | atom img dt enc =>
    generalize p.ty = ty at img dt
    cases img with
    | scalar rep =>
      obtain ⟨rfl,rfl⟩ := dt.eq (DataType.scalar lp _)
      exact ⟨_,rep,enc⟩

theorem Contents.slice {xs : Vector k.denote (n.eval env)} (lp : LP64 w)
    (h : Contents env Γ w f.mem (.array n (.scalar k)) xs p sz)
    (addr : Points w f a p) : Slice w k (n.eval env) f a xs := by
  cases h with
  | atom img => cases img
  | @array _ _ _ count width _ step size leaf numeric _ within cells =>
    have ty := numeric k rfl
    rw [ty, leafSize_scalar] at size
    cases size
    change Except.ok 1 = _ at step
    cases step
    have ptr : PointerValue w f a k p.b p.off := ⟨by rw [addr.type,ty],addr.val,addr.plain⟩
    obtain ⟨blk,hb,alive,_⟩ := within
    refine ⟨_,_,ptr,⟨blk,hb,alive⟩,fun i => ?_⟩
    simpa [Place.row,Place.atOffset] using Contents.scalar lp (cells i)

theorem Contents.load (lp : LP64 w) (h : Contents env Γ w f.mem t x p sz)
    (addr : Points w f a p) (ok : VerifiedCCde.load t a s = .ok (e,s)) :
    MeaningOf env Γ w t f e x := by
  cases h with
  | atom img dt enc =>
    obtain ⟨d,hd,place⟩ := addr.dest
    rw [load_value img.byValue hd] at ok
    cases ok
    exact img.read place.type place.shape (Settles.read (place.access dt) enc place.val place.shape)
  | record ty desc within cells =>
    cases ok
    exact ⟨_,_,addr,.record ty desc within cells⟩
  | @array t n p count width xs step size leaf numeric small within cells =>
    cases ok
    have arr := Contents.array (env := env) (n := n) (xs := xs) step size leaf numeric small within cells
    cases t with
    | scalar k => exact arr.slice lp addr
    | _ => exact ⟨_,_,addr,arr⟩

theorem material_pointer (r : Region) (t : Ty) :
    Material w (MeaningOf env Γ w (.ptr t r)) := by
  rintro f a x ⟨p,h,dt,addr⟩
  refine ⟨_,_,_,_,addr.type.symm ▸ dt,Encoding.pointer p.ptr,addr.val,?_⟩
  intro g d eq form ev
  exact ⟨p,h,dt,Points.result form (eq.trans addr.type) ev⟩

end LeanGen.VerifiedCCde.Preservation
