import LeanGen.VerifiedCCde.Preservation.Workspace

/-! Read coverage information for each subexpression from the declaration
table. A variable in the current interval belongs either to the enclosing
block or to one of the nested scopes. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

def Table (root : Store) (t : Context) : Prop :=
  ∀ (i : Nat) v, t.locals[i]? = some v → v.name = s!"v{i}" ∧ root.act.localVar v.name = some v

def Older (s : Context) : Prop :=
  ∀ id ∈ s.block.names.toList, PriorName s.locals.size id

structure Covers (root : Store) (u : Context) (names : List String) (s t : Context) : Prop where
  old : Older s
  table : Table root t
  uses : ∀ name, Uses t name → Uses u name
  active : ∀ id, InRange s.locals.size t.locals.size id →
    (id ∈ names ↔ id ∈ t.block.names.toList)

variable {root : Store} {s t u d m : Context} {v : LocalVar} {names : List String}
    {i j lo hi : Nat} {id : String}

theorem InRange.enlarge (h : InRange i j id) (l : lo ≤ i) (r : j ≤ hi) :
    InRange lo hi id := by
  obtain ⟨k,le,lt,rfl⟩ := h
  exact ⟨k,Nat.le_trans l le,Nat.lt_of_lt_of_le lt r,rfl⟩

theorem InRange.excludes (h : InRange i j id) (old : PriorName i id) : False := by
  obtain ⟨k,le,lt,rfl⟩ := h
  exact prior_disjoint old le rfl

theorem InRange.prior (h : InRange i j id) : PriorName j id := by
  obtain ⟨k,_,lt,rfl⟩ := h
  exact .inr ⟨k,lt,rfl⟩

theorem Older.advance (old : Older s) (h : Extends s t) : Older t := by
  intro id mem
  obtain ⟨ids,eq,fresh,_⟩ := h.added
  rw [eq,List.mem_append] at mem
  rcases mem with prev | new
  · exact (old id prev).mono h.size
  · exact (fresh.fresh id new).prior

theorem Table.restrict (h : Table root u) (pref : List.IsPrefix t.locals.toList u.locals.toList) :
    Table root t := by
  intro i v get
  obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp get
  obtain ⟨tail,eq⟩ := pref
  apply h i v
  have above : u.locals.toList[i]? = some v := by
    rw [← eq,List.getElem?_append_left (by simpa using lt)]
    simpa using get
  simpa using above

theorem Table.local (h : Table root t) (mem : v ∈ t.locals) :
    root.act.localVar v.name = some v := by
  obtain ⟨i,get⟩ := Array.mem_iff_getElem?.mp mem
  exact (h i v get).2

theorem Table.index (h : Table root t) (mem : v ∈ t.locals) (eq : v.name = s!"v{i}") :
    i < t.locals.size := by
  obtain ⟨j,get⟩ := Array.mem_iff_getElem?.mp mem
  have same := name_eq.mp (eq.symm.trans (h j v get).1)
  exact same.symm ▸ (Array.getElem?_eq_some_iff.mp get).choose

theorem Extends.captured (h : Extends (inner s) t) :
    NewNames s.locals.size t.locals.size t.block.names.toList := by
  obtain ⟨ids,eq,fresh,_⟩ := h.added
  have same : t.block.names.toList = ids := by simpa [inner] using eq
  rw [same]
  exact fresh

theorem Extends.emptyCapture (h : Extends (inner s) t) (empty : t.block.statements.isEmpty) :
    t.block.names.toList = [] := by
  obtain ⟨ids,eq,_,vacant⟩ := h.added
  have none := vacant (by simpa [inner,Array.isEmpty_iff] using empty)
  simpa [inner,none] using eq

theorem Extends.declarations (h : Extends (inner s) t) (table : Table root t) :
    LocalNames root t.block.names.toList := by
  intro id mem
  obtain ⟨i,le,lt,rfl⟩ := h.captured.fresh _ mem
  have get := Array.getElem?_eq_getElem lt
  exact ⟨_,(table i _ get).1,(table i _ get).2,(h.numbered i le _ get).2⟩

theorem Covers.left (h : Covers root u names s t) (r : Extends d t) : Covers root u names s d := by
  refine ⟨h.old,h.table.restrict r.locals,fun n use => h.uses n (r.uses n use),?_⟩
  intro id inside
  rw [h.active id (inside.enlarge (Nat.le_refl _) r.size)]
  obtain ⟨extra,eq,add,_⟩ := r.added
  rw [eq,List.mem_append]
  exact ⟨fun h => h.elim (fun x => x) (fun added => ((add.fresh id added).excludes inside.prior).elim),
    Or.inl⟩

theorem Covers.right (h : Covers root u names s t) (l : Extends s d) : Covers root u names d t :=
  ⟨h.old.advance l,h.table,h.uses,fun id inside =>
    h.active id (inside.enlarge l.size (Nat.le_refl _))⟩

theorem Covers.nested (table : Table root t) (uses : ∀ name, Uses t name → Uses u name)
    (apart : ∀ id, InRange s.locals.size t.locals.size id → id ∉ names) :
    Covers root u (names ++ t.block.names.toList) (inner s) t := by
  refine ⟨by simp [Older,inner],table,uses,?_⟩
  intro id range
  rw [List.mem_append]
  exact or_iff_right (apart id range)

end LeanGen.VerifiedCCde.Preservation
