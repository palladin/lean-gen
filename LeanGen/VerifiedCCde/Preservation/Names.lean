import Std.Data.String.ToNat
import LeanGen.VerifiedCCde.Preservation.Builder

/-! The builder uses different namespaces for parameters and local
variables. An expression introduces names from a fresh interval, and
a branch contributes only its own names to its block. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

def InRange (lo hi : Nat) (id : String) : Prop :=
  ∃ i : Nat, lo ≤ i ∧ i < hi ∧ id = s!"v{i}"

structure NewNames (lo hi : Nat) (names : List String) : Prop where
  unique : names.Nodup
  fresh : ∀ id ∈ names, InRange lo hi id

def Added (s t : Context) : Prop :=
  ∃ ids, t.block.names.toList = s.block.names.toList ++ ids ∧
    NewNames s.locals.size t.locals.size ids ∧
    (t.block.statements = s.block.statements → ids = [])

structure PlainLocal (v : LocalVar) : Prop where
  data : valueType v.type = true
  align : ∀ ctx, alignment v.type ctx = .ok (v.align,ctx)
  temporary : v.notRegisterable = false

def Numbered (s t : Context) : Prop :=
  ∀ i, s.locals.size ≤ i → ∀ v, t.locals[i]? = some v →
    v.name = s!"v{i}" ∧ PlainLocal v

variable {i j lo mid hi : Nat} {s t u : Context} {v : LocalVar} {name : String}

@[simp] theorem name_eq : s!"v{i}" = s!"v{j}" ↔ i = j := by
  change "v" ++ toString i = "v" ++ toString j ↔ _
  simp [Nat.toString_eq_repr]

@[simp] theorem param_ne : s!"a{i}" ≠ s!"v{j}" := by
  intro eq
  change "a" ++ toString i = "v" ++ toString j at eq
  have := congrArg String.toList eq
  simp at this

theorem NewNames.nil (lo hi : Nat) : NewNames lo hi [] :=
  ⟨by simp,by simp⟩

theorem NewNames.append {xs ys : List String} (l : NewNames lo mid xs) (r : NewNames mid hi ys)
    (a : lo ≤ mid) (b : mid ≤ hi) : NewNames lo hi (xs ++ ys) := by
  constructor
  · rw [List.nodup_append]
    refine ⟨l.unique,r.unique,?_⟩
    intro x hx y hy eq
    obtain ⟨i,_,li,rfl⟩ := l.fresh _ hx
    obtain ⟨j,rj,_,rfl⟩ := r.fresh _ hy
    exact (Nat.ne_of_lt (Nat.lt_of_lt_of_le li rj)) (name_eq.mp eq)
  · intro x hx
    rcases List.mem_append.mp hx with left | right
    · obtain ⟨i,le,lt,eq⟩ := l.fresh _ left
      exact ⟨i,le,Nat.lt_of_lt_of_le lt b,eq⟩
    · obtain ⟨i,le,lt,eq⟩ := r.fresh _ right
      exact ⟨i,Nat.le_trans a le,lt,eq⟩

theorem Added.same (h : t.block.names = s.block.names) : Added s t :=
  ⟨[],by simp [h],.nil ..,fun _ => rfl⟩

theorem Added.declare (name : v.name = s!"v{s.locals.size}") (steps : Array InitStep) :
    Added s (declared s v steps) := by
  refine ⟨[v.name],by simp [declared],⟨by simp,?_⟩,?_⟩
  · rintro _ h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨_,Nat.le_refl _,by simp [declared],name⟩
  · intro eq
    have := congrArg Array.size eq
    simp [declared] at this

theorem Added.trans (l : Added s t) (r : Added t u)
    (a : s.locals.size ≤ t.locals.size) (b : t.locals.size ≤ u.locals.size)
    (left : List.IsPrefix s.block.statements.toList t.block.statements.toList)
    (right : List.IsPrefix t.block.statements.toList u.block.statements.toList) : Added s u := by
  obtain ⟨xs,hx,x,ex⟩ := l
  obtain ⟨ys,hy,y,ey⟩ := r
  refine ⟨xs ++ ys,by simp [hx,hy],x.append y a b,?_⟩
  intro empty
  rw [empty] at right
  have eq := Array.toList_inj.mp (left.eq_of_length_le right.length_le)
  simp [ex eq.symm,ey (empty.trans eq)]

theorem Numbered.same (h : t.locals = s.locals) : Numbered s t := by
  intro i le v get
  rw [h, Array.getElem?_eq_none le] at get
  contradiction

theorem Numbered.declare (name : v.name = s!"v{s.locals.size}") (ok : PlainLocal v)
    (steps : Array InitStep) : Numbered s (declared s v steps) := by
  intro i le w get
  obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp get
  simp only [declared,Array.size_push] at lt
  have eq : i = s.locals.size := by omega
  subst i
  simp [declared] at get
  exact get ▸ And.intro name ok

theorem Numbered.trans (l : Numbered s t) (r : Numbered t u)
    (pref : List.IsPrefix t.locals.toList u.locals.toList) : Numbered s u := by
  intro i le v get
  by_cases next : t.locals.size ≤ i
  · exact r i next v get
  · have lt := Nat.lt_of_not_ge next
    apply l i le v
    obtain ⟨tail,eq⟩ := pref
    have above : u.locals.toList[i]? = some v := by simpa using get
    rw [← eq,List.getElem?_append_left (by simpa using lt)] at above
    simpa using above

theorem valueType_cases {ty : QualType} (h : valueType ty = true) :
    ty = scalar .u8 ∨ ty = scalar .u16 ∨ ty = scalar .u32 ∨ ty = word ∨ ty = flag ∨
      ∃ elem, ty = ptr elem := by
  unfold valueType at h
  split at h
  · split at h
    · exact .inl (of_decide_eq_true h)
    · exact .inr (.inl (of_decide_eq_true h))
    · exact .inr (.inr (.inl (of_decide_eq_true h)))
    · exact .inr (.inr (.inr (.inl (of_decide_eq_true h))))
    · exact .inr (.inr (.inr (.inr (.inl (of_decide_eq_true h)))))
    · contradiction
  · exact .inr (.inr (.inr (.inr (.inr ⟨_,of_decide_eq_true h⟩))))
  · contradiction

theorem PlainLocal.of_alignment {ty : QualType} {n : Nat}
    (ok : valueType ty = true) (built : alignment ty s = .ok (n,s)) :
    PlainLocal (localVar t ty n false) := by
  refine ⟨ok,?_,rfl⟩
  intro ctx
  rcases valueType_cases ok with rfl | rfl | rfl | rfl | rfl | ⟨elem,rfl⟩ <;> cases built <;> rfl

end LeanGen.VerifiedCCde.Preservation
