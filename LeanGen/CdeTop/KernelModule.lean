import LeanGen.CdeTop.Kernel

/-! Backend-independent modules of named kernels with typed references to previous definitions. -/

set_option autoImplicit false
namespace LeanGen.CdeTop

/-- The binding name and signature of a declaration in a kernel module. -/
structure Prototype where
  name : String
  params : List Param
  result : Cde.Scalar

/-- A reference to an earlier definition. The most recent declaration is at the head. -/
inductive Declared : List Prototype → Prototype → Type where
  | here {scope p} : Declared (p :: scope) p
  | there {scope p q} : Declared scope p → Declared (q :: scope) p

/-- Symbols supplied by a particular linker, indexed by definition position. -/
abbrev Symbols (S : List Param → Cde.Scalar → Type) (scope : List Prototype) :=
  {p : Prototype} → Declared scope p → S p.params p.result

abbrev References (C : CdeTop) := Symbols (Ref C)

def Symbols.empty (S : List Param → Cde.Scalar → Type) : Symbols S [] := fun {_} i => nomatch i

def Symbols.push {S : List Param → Cde.Scalar → Type} {scope : List Prototype} {p : Prototype}
    (prior : Symbols S scope) (symbol : S p.params p.result) : Symbols S (p :: scope)
  | _, .here => symbol
  | _, .there i => prior i

def References.symbols {C : CdeTop} {scope : List Prototype} (refs : References C scope) : Symbols C.Symbol scope :=
  fun {_} i => (refs i).symbol

@[simp] theorem References.symbols_push {C : CdeTop} {scope : List Prototype} {p : Prototype}
    (refs : References C scope) (f : Ref C p.params p.result) :
    @symbols C _ (Symbols.push (p := p) refs f) = @Symbols.push _ _ p (symbols refs) f.symbol := by
  funext q i
  cases i <;> rfl

def Symbols.entries {S : List Param → Cde.Scalar → Type} :
    (scope : List Prototype) → Symbols S scope → Array (Entry S)
  | [], _ => #[]
  | p :: scope, s => (entries scope (fun {_} i => s (.there i))).push ⟨p.name,s .here⟩

theorem Symbols.entries_push {S : List Param → Cde.Scalar → Type} {scope : List Prototype} {p : Prototype}
    (s : Symbols S scope) (v : S p.params p.result) :
    entries (p :: scope) (Symbols.push (p := p) s v) = (entries scope s).push ⟨p.name,v⟩ := rfl

theorem Symbols.mem_entries {S : List Param → Cde.Scalar → Type} {scope : List Prototype}
    (s : Symbols S scope) {p : Prototype} (i : Declared scope p) : ⟨p.name,s i⟩ ∈ entries scope s := by
  induction i with
  | here => exact Array.mem_push.mpr (.inr rfl)
  | there j ih => exact Array.mem_push.mpr (.inl (ih (fun {_} k => s (.there k))))

theorem Symbols.of_mem_entries {S : List Param → Cde.Scalar → Type} {scope : List Prototype}
    (s : Symbols S scope) {e : Entry S} (h : e ∈ entries scope s) :
    ∃ (p : Prototype) (i : Declared scope p), e = ⟨p.name,s i⟩ := by
  induction scope with
  | nil => simp [entries] at h
  | cons p tail ih =>
    rcases Array.mem_push.mp h with old | rfl
    · obtain ⟨q,i,same⟩ := ih (fun {_} k => s (.there k)) old
      exact ⟨q,.there i,same⟩
    · exact ⟨p,.here,rfl⟩

theorem Symbols.any_name_eq {S T : List Param → Cde.Scalar → Type} {scope : List Prototype}
    (a : Symbols S scope) (b : Symbols T scope) (name : String) :
    (entries scope a).any (·.name == name) = (entries scope b).any (·.name == name) := by
  induction scope with
  | nil => simp [entries]
  | cons p tail ih =>
    simp only [entries,Array.any_push]
    rw [ih (fun {_} i => a (.there i)) (fun {_} i => b (.there i))]

/-- A procedure built from the kernel operations and the typed references already in scope. -/
structure OpenKernel (scope : List Prototype) (ps : List Param) (r : Cde.Scalar) where
  build (C : Operations) : Symbols C.Symbol scope → C.Proc ps r
  construction (A B : Operations) (R : Operations.Relation A B)
      (left : Symbols A.Symbol scope) (right : Symbols B.Symbol scope) :
    (∀ {p : Prototype} (i : Declared scope p), R.symbol p.params p.result (left i) (right i)) →
      Operations.Derives R (.proc ps r) (build A left) (build B right)

/-- As for standalone kernels, infer the construction proof from the written operations. -/
def OpenKernel.of {scope : List Prototype} {ps : List Param} {r : Cde.Scalar}
    (build : (C : Operations) → Symbols C.Symbol scope → C.Proc ps r)
    (construction : ∀ (A B : Operations) (R : Operations.Relation A B)
      (left : Symbols A.Symbol scope) (right : Symbols B.Symbol scope),
      (∀ {p : Prototype} (i : Declared scope p), R.symbol p.params p.result (left i) (right i)) →
        Operations.Derives R (.proc ps r) (build A left) (build B right) := by
          intro A B R left right supplied
          repeat' (have available := supplied LeanGen.CdeTop.Declared.here
                   replace supplied := fun {p} (i : LeanGen.CdeTop.Declared _ p) => supplied (.there i))
          cde_derivation) : OpenKernel scope ps r := ⟨build,construction⟩

def Kernel.openIn {ps : List Param} {r : Cde.Scalar} (p : Kernel ps r) (scope : List Prototype) :
    OpenKernel scope ps r := ⟨fun C _ => p.build C, fun A B R _ _ _ => p.construction A B R⟩

/-- Each step is an ordinary final definition. The type of the remaining declarations
makes every earlier reference available and tracks every export in the completed module. -/
inductive Declarations : List Prototype → List Prototype → Type 1 where
  | done {scope} : Declarations scope scope
  | define {scope exports} (p : Prototype) (body : OpenKernel scope p.params p.result)
      (rest : Declarations (p :: scope) exports) : Declarations scope exports

abbrev KernelModule (exports : List Prototype) := Declarations [] exports

/-- Interpret the declaration sequence with the existing module builder and select exports. -/
def Declarations.build {scope exports : List Prototype} {α : Type}
    (m : Declarations scope exports) (C : CdeTop) (earlier : References C scope)
    (select : References C exports → α) : C.Module α :=
  match m with
  | .done => pure (select earlier)
  | .define p body rest => do
    let f ← C.define p.name (body.build C (References.symbols earlier))
    rest.build C (Symbols.push (p := p) earlier f) select

def Declarations.selected {scope exports : List Prototype} {p : Prototype} (m : Declarations scope exports)
    (entry : Declared exports p) (C : CdeTop) (earlier : References C scope) : C.Module (Ref C p.params p.result) :=
  m.build C earlier (fun refs => refs entry)

theorem Declarations.visit_define_ok {scope exports : List Prototype} {α : Type} (C : CdeTop)
    {q : Prototype} (body : OpenKernel scope q.params q.result) (rest : Declarations (q :: scope) exports)
    (prior : References C scope) (select : References C exports → α) (link : BindProc C)
    {value : α} {all : Array (Entry C.Symbol)}
    (run : Module.linkWith.visit @link ((define q body rest).build C prior select)
      (Symbols.entries scope (References.symbols prior)) = .ok (value,all)) :
    (Symbols.entries scope (References.symbols prior)).any (·.name == q.name) = false ∧
      ∃ f : Ref C q.params q.result, f.name = q.name ∧
        link (Symbols.entries scope (References.symbols prior)) q.name (body.build C (References.symbols prior)) = .ok f.symbol ∧
        Module.linkWith.visit @link (rest.build C (Symbols.push (p := q) prior f) select)
          (Symbols.entries (q :: scope) (References.symbols (Symbols.push (p := q) prior f))) = .ok (value,all) := by
  rw [build] at run
  simpa only [References.symbols_push, Symbols.entries_push] using Module.of_visit_define C q.name
    (body.build C (References.symbols prior)) (fun f => rest.build C (Symbols.push (p := q) prior f) select)
    @link _ run

/-- Build an ordinary module and package its actual definition references as exports. -/
def KernelModule.toModule {exports : List Prototype} {α : Type} (m : KernelModule exports) (C : CdeTop)
    (select : References C exports → α) : C.Module α :=
  m.build C (Symbols.empty _) select

/-- Select any defined procedure as a typed export of the ordinary module. -/
def KernelModule.exportProcedure {exports : List Prototype} {p : Prototype} (m : KernelModule exports)
    (entry : Declared exports p) (C : CdeTop) : C.Module (Ref C p.params p.result) :=
  m.toModule C (fun refs => refs entry)

end LeanGen.CdeTop
