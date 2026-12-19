import LeanGen.VerifiedCCde.Preservation.Provision
import LeanGen.VerifiedCCde.Preservation.Expressions

/-! A function's declaration table is the concatenation of the parameters
and the generated locals. The two name prefixes prevent an argument from
shadowing a local. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

def ParameterNames (s : Context) :=
  ∀ p ∈ s.params, ∃ i : Nat, p.var.name = s!"a{i}"

def Named (t : Context) :=
  ∀ (i : Nat) v, t.locals[i]? = some v → v.name = s!"v{i}"

variable {env : Cde.Dim.Env} {R S : Relation env} {s t : Context}
    {args : List Native.Actual} {f root : Store} {w : World} {base : Nat}

theorem Formals.names (h : Formals env R s args S t) (valid : ParameterNames s) :
    ParameterNames t := by
  induction h with
  | nil => exact valid
  | @scalar R S s t k x rest next ih =>
    apply ih
    intro p mem
    rw [pushParam,Array.mem_push] at mem
    rcases mem with prev | rfl
    · exact valid p prev
    · exact ⟨s.params.size,rfl⟩
  | @array R S s t k xs rest size next ih =>
    apply ih
    intro p mem
    simp only [pushArray,pushParam,Array.mem_push] at mem
    rcases mem with (prev | rfl) | rfl
    · exact valid p prev
    · exact ⟨s.params.size,rfl⟩
    · exact ⟨s.params.size+1,by simp [formal]⟩

theorem Formals.locals (h : Formals env R s args S t) : t.locals = s.locals := by
  induction h with
  | nil => rfl
  | scalar _ ih | array _ _ ih => exact ih

theorem Named.table (h : Named t) (params : ParameterNames t) (body : root.act.body = functionBody t) :
    Table root t := by
  intro i v get
  have name := h i v get
  refine ⟨name,?_⟩
  unfold Act.localVar
  rw [body,List.find?_append]
  have empty : ((functionBody t).params.toList.map (·.var)).find? (·.name == v.name) = none := by
    apply List.find?_eq_none.mpr
    intro x mem
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
    obtain ⟨j,eq⟩ := params p (Array.mem_toList_iff.mp hp)
    rw [eq,name,beq_iff_eq]
    exact param_ne
  rw [empty]
  change t.locals.toList.find? (·.name == v.name) = some v
  obtain ⟨lt,eq⟩ := Array.getElem?_eq_some_iff.mp get
  refine List.find?_eq_some_iff_getElem.mpr ⟨by simp,i,by simpa using lt,by simpa using eq,?_⟩
  intro j hj
  have get' := Array.getElem?_eq_getElem (Nat.lt_trans hj lt)
  have ne : s!"v{j}" ≠ s!"v{i}" := fun eq => (Nat.ne_of_lt hj) (name_eq.mp eq)
  simp only [Array.getElem_toList,h _ _ get',name,Bool.not_eq_true',beq_eq_false_iff_ne]
  exact ne

theorem Extends.table (h : Extends s t) (none : s.locals = #[]) (params : ParameterNames s)
    (body : root.act.body = functionBody t) : Table root t := by
  apply Named.table _ _ body
  · intro i v get
    exact (h.numbered i (by simp [none]) v get).1
  · unfold ParameterNames; rw [h.params]; exact params

def Start (w : World) (base : Nat) (root : Store) (cut : Nat) : Assertion :=
  fun f => Working w base root f ∧ Keeps base cut root f

theorem Start.workspace {cut : Nat} :
    Workspace w base root cut [] (Start w base root cut) :=
  ⟨fun _ h => h.1,by simp,fun _ _ h work keep _ => ⟨work,h.2.trans keep⟩⟩

theorem Formals.calls {w : World} {P : Assertion} (h : Formals env R s args S t)
    (prior : Calls w P R) : Calls w P S := by
  induction h with
  | nil => exact prior
  | scalar _ ih | array _ _ ih => exact ih prior

theorem Formals.scope {m : Model env} {P : Assertion}
    (h : Formals env (empty env) {} args S t)
    (given : ∀ f, P f → Supplied m.base f 0 args)
    (valid : ∀ f, P f → ∀ g, Keeps m.base t.locals.size f g → m.valid t g) :
    Scope m S t P (ρ := .empty) () := by
  have dims : Dimensions m.world m.base P {} env := by
    intro i e found
    simp at found
  obtain ⟨bound,sizes⟩ := h.bindings m.target (storage := m.storage) Bindings.empty dims given
  exact ⟨h.calls (fun h => False.elim h),bound,sizes,valid,fun _ _ g _ => m.empty g⟩

end LeanGen.VerifiedCCde.Preservation
