import LeanGen.VerifiedCCde.Preservation.Expressions
import LeanGen.VerifiedCCde.Preservation.Points

/-! Tie lexical regions to actual allocation identities. The constructors of
Alias follow only Cde's ways of obtaining and projecting an address. Contents
relates a whole Cde object to its bytes, recursively down to typed cells. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Cde (Ty Region Dim Field Location Suffix)

structure Atlas where
  roots : Region → Option Place
  layouts : Array Composite

abbrev Ref (env : Dim.Env) (r : Region) (t : Ty) := Location (r.denoteIn env) (t.denoteIn env)

def leafSize (cs : Array Composite) (ty : QualType) :=
  LeanCFrontend.Check.sizeOfTy .x86_64_linux (program #[] cs) ty.ty

def Place.row (p : Place) (i count width : Nat) : Place :=
  p.atOffset (i * count * width) p.ty

def Place.field (p : Place) (mb : Member) : Place :=
  p.atOffset mb.offset mb.type

abbrev liftRef {env : Dim.Env} {r : Region} {t : Ty} (cell : Ty) (loc : Ref env r t) :
    Ref env (.local cell r) t :=
  (Suffix.under .here).location (types := .ofEnv env) loc

abbrev fieldRef {env : Dim.Env} {r : Region} {t u : Ty} (sel : Field t u) (loc : Ref env r t) :
    Ref env r u := Semantics.fieldLocation (types := .ofEnv env) sel loc

abbrev fieldValue {env : Dim.Env} {t u : Ty} (sel : Field t u) (x : t.denoteIn env) :
    u.denoteIn env :=
  (Semantics.fieldLocation (types := .ofEnv env) (σ := t.denoteIn env × Unit) sel Location.fst).get (x,())

inductive Alias (env : Dim.Env) (Γ : Atlas) :
    {r : Region} → {t : Ty} → Ref env r t → Place → Prop where
  | root {r : Region} {t : Ty} {p : Place} (found : Γ.roots (.local t r) = some p) :
    Alias env Γ (r := .local t r) (t := t) Location.fst p
  | outer {r : Region} {t : Ty} {loc : Ref env r t} {p : Place}
      (cell : Ty) (h : Alias env Γ loc p) :
    Alias env Γ (liftRef cell loc) p
  | field {r : Region} {t u : Ty} {loc : Ref env r t} {p : Place}
      {id : Nat} {mb : Member} (sel : Field t u) (h : Alias env Γ loc p)
      (ty : p.ty = qual (.composite id)) (got : memberOf Γ.layouts id sel.index = some mb) :
    Alias env Γ (fieldRef sel loc) (p.field mb)
  | element {r : Region} {t : Ty} {n : Dim} {loc : Ref env r (.array n t)} {p : Place}
      {count width : Nat} (i : Fin (n.eval env)) (h : Alias env Γ loc p)
      (step : stride t = .ok count) (size : leafSize Γ.layouts p.ty = some width) :
    Alias env Γ (r := r) (t := t) (Semantics.elementLocation loc i) (p.row i count width)

/-- Raw values preserve the interpretation of floating encodings and
the identity of stored pointers. -/
inductive Image (env : Dim.Env) (Γ : Atlas) (w : World) :
    (t : Ty) → t.denoteIn env → QualType → Val → Prop where
  | scalar {k : Cde.Scalar} {x : k.denote} {n : Nat} (rep : Represents k x n) :
    Image env Γ w (.scalar k) x (VerifiedCCde.scalar k) (.int n)
  | index {n : Nat} (fits : n < 2 ^ 64) : Image env Γ w .index n word (.int n)
  | fin {n : Dim} {i : Fin (n.eval env)} (fits : i.val < 2 ^ 64) :
    Image env Γ w (.fin n) i word (.int i.val)
  | bool (v : Bool) : Image env Γ w .bool v flag (.int (flagValue v))
  | pointer {r : Region} {t : Ty} {loc : Ref env r t} {p : Place}
      (h : Alias env Γ loc p) (target : DataType w (ptr p.ty) .ptr 8) :
    Image env Γ w (.ptr t r) loc (ptr p.ty) (.ptr p.ptr)

inductive Leaf : QualType → Prop where
  | integer (k : LeanCFrontend.IntKind) : Leaf (qual (.int k))
  | pointer (ty : QualType) : Leaf (ptr ty)
  | record (id : Nat) : Leaf (qual (.composite id))

structure Part where
  member : Member
  width : Nat

abbrev Parts (t : Ty) := {u : Ty} → Field t u → Part

structure Layout (Γ : Atlas) (t : Ty) (id sz : Nat) (parts : Parts t) : Prop where
  size : compSize Γ.layouts id = some sz
  get : ∀ {u} (field : Field t u), memberOf Γ.layouts id field.index = some (parts field).member
  leaf : ∀ {u} (field : Field t u), Leaf (parts field).member.type
  plain : ∀ {u} (field : Field t u), (parts field).member.type.quals.volatile = false
  fits : ∀ {u} (field : Field t u), (parts field).member.offset + (parts field).width ≤ sz
  ordered : ∀ {u v} (a : Field t u) (b : Field t v), a.index < b.index →
    (parts a).member.offset + (parts a).width ≤ (parts b).member.offset

inductive Contents (env : Dim.Env) (Γ : Atlas) (w : World) (m : Mem) :
    (t : Ty) → t.denoteIn env → Place → Nat → Prop where
  | atom {t : Ty} {x : t.denoteIn env} {p : Place} {z : Val} {c : Chunk} {al : Nat}
      (img : Image env Γ w t x p.ty z) (dt : DataType w p.ty c al)
      (enc : Encoded m p.b p.off c al z) :
    Contents env Γ w m t x p c.size
  | array {t : Ty} {n : Dim} {p : Place} {count width : Nat}
      {xs : Vector (t.denoteIn env) (n.eval env)}
      (step : stride t = .ok count) (size : leafSize Γ.layouts p.ty = some width)
      (leaf : Leaf p.ty)
      (numeric : ∀ k, t = .scalar k → p.ty = scalar k)
      (small : n.eval env * count < 2 ^ 64)
      (within : InBounds m p.b (p.off + n.eval env * (count * width)))
      (cells : ∀ i : Fin (n.eval env), Contents env Γ w m t xs[i] (p.row i count width) (count * width)) :
    Contents env Γ w m (.array n t) xs p (n.eval env * (count * width))
  | record {name : String} {t rest : Ty} {p : Place} {id sz : Nat}
      {x : (Ty.member name t rest).denoteIn env} {parts : Parts (.member name t rest)}
      (ty : p.ty = qual (.composite id))
      (desc : Layout Γ (.member name t rest) id sz parts)
      (within : InBounds m p.b (p.off + sz))
      (fields : ∀ {u} (sel : Field (.member name t rest) u),
        Contents env Γ w m u (fieldValue sel x) (p.field (parts sel).member) (parts sel).width) :
    Contents env Γ w m (.member name t rest) x p sz

def Stack (env : Dim.Env) (Γ : Atlas) (w : World) (m : Mem) :
    (r : Region) → r.denoteIn env → Prop
  | .empty, _ => True
  | .local t r, st =>
    (∃ p sz, Γ.roots (.local t r) = some p ∧ Contents env Γ w m t st.1 p sz) ∧
    Stack env Γ w m r st.2

structure Valid (env : Dim.Env) (Γ : Atlas) (w : World) (s : Context) (f : Store) : Prop where
  included : List.IsPrefix s.composites.toList Γ.layouts.toList
  program : w.program.comps f.act.unit = Γ.layouts
  assigned : ∀ {t r p}, Γ.roots (.local t r) = some p →
    ∃ x sz, Contents env Γ w f.mem t x p sz

def references (env : Dim.Env) (Γ : Atlas) (w : World) (r : Region) (t : Ty) :
    ValueRel (Ref env r t) :=
  fun f a loc => ∃ p, Alias env Γ loc p ∧ DataType w (ptr p.ty) .ptr 8 ∧ Points w f a p

def objects (env : Dim.Env) (Γ : Atlas) (w : World) : StorageRel env
  | .ptr t r => references env Γ w r t
  | t => fun f a x => ∃ p sz, Points w f a p ∧ Contents env Γ w f.mem t x p sz

def memoryModel (env : Dim.Env) (Γ : Atlas) (w : World) (lp : LP64 w) (base : Nat) :
    Model env where
  world := w
  target := lp
  base := base
  storage := objects env Γ w
  valid := Valid env Γ w
  live := fun r st f => Stack env Γ w f.mem r st
  outer := fun _ _ h => h.2
  empty := by intros; trivial

variable {env : Dim.Env} {Γ : Atlas} {w : World} {m : Mem} {r ρ : Region}
    {t u : Ty} {p : Place} {loc : Ref env r t} {x : t.denoteIn env}
    {sz : Nat} {s : Context} {f : Store}

theorem Alias.borrow (h : Alias env Γ loc p) (path : Suffix r ρ) :
    Alias env Γ (r := ρ) (t := t) (path.location (types := .ofEnv env) loc) p := by
  induction path with
  | here => exact h
  | under _ ih => exact .outer _ ih

theorem field_get {σ : Type} (sel : Field t u)
    (a : Location σ (t.denoteIn env)) (st : σ) :
    (Semantics.fieldLocation (types := .ofEnv env) sel a).get st = fieldValue sel (a.get st) := by
  induction sel generalizing σ with
  | here => rfl
  | there field ih =>
    rw [Semantics.fieldLocation, ih]
    conv => rhs; unfold fieldValue; rw [Semantics.fieldLocation, ih]
    rfl

theorem Contents.project (h : Contents env Γ w m t x p sz)
    (sel : Field t u) {id : Nat} {mb : Member} (ty : p.ty = qual (.composite id))
    (got : memberOf Γ.layouts id sel.index = some mb) :
    ∃ len, Contents env Γ w m u (fieldValue sel x) (p.field mb) len := by
  cases h with
  | atom img => cases sel <;> cases img
  | array => cases sel
  | record eq desc _ children =>
    rw [ty] at eq
    simp [qual] at eq
    subst id
    rw [desc.get sel] at got
    cases got
    exact ⟨_,children sel⟩

theorem Contents.index {n : Dim} {xs : Vector (t.denoteIn env) (n.eval env)} {count width : Nat}
    (h : Contents env Γ w m (.array n t) xs p sz)
    (i : Fin (n.eval env)) (step : stride t = .ok count) (size : leafSize Γ.layouts p.ty = some width) :
    Contents env Γ w m t xs[i] (p.row i count width) (count * width) := by
  cases h with
  | atom img => cases img
  | array st eq _ _ _ _ children =>
    rw [st] at step; cases step
    rw [eq] at size; cases size
    exact children i

theorem Alias.contents (h : Alias env Γ loc p) {st : r.denoteIn env}
    (live : Stack env Γ w m r st) :
    ∃ sz, Contents env Γ w m t (loc.get st) p sz := by
  induction h with
  | root found =>
    obtain ⟨_,_,eq,cell⟩ := live.1
    rw [found] at eq
    cases eq
    exact ⟨_,cell⟩
  | outer _ _ ih => exact ih live.2
  | field sel _ ty mb ih =>
    obtain ⟨_,cell⟩ := ih live
    rw [fieldRef,field_get]
    exact cell.project sel ty mb
  | element i _ step size ih =>
    obtain ⟨_,cell⟩ := ih live
    exact ⟨_,cell.index i step size⟩

theorem Valid.located (h : Valid env Γ w s f) (addr : Alias env Γ loc p) :
    ∃ x sz, Contents env Γ w f.mem t x p sz := by
  induction addr with
  | root found => exact h.assigned found
  | outer _ _ ih => exact ih
  | field sel _ ty mb ih =>
    obtain ⟨x,_,cell⟩ := ih
    exact ⟨_,cell.project sel ty mb⟩
  | element i _ step size ih =>
    obtain ⟨_,_,cell⟩ := ih
    exact ⟨_,_,cell.index i step size⟩

end LeanGen.VerifiedCCde.Preservation
