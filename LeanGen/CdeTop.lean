import LeanGen.Cde

/-! Tagless-final, nonrecursive top-level procedures over scalars and arrays. -/

set_option autoImplicit false

namespace LeanGen
namespace CdeTop

/-- A writable argument borrows storage for the duration of a standalone call. -/
inductive Access where
  | read
  | write

/-- A read-only array is one formal argument. Its length is bound with its data. -/
inductive Param where
  | base (kind : Cde.Scalar)
  | array (element : Cde.Scalar)
  deriving DecidableEq

/-- The native Lean input for a formal parameter. -/
abbrev Param.Input : Param → Type
  | .base k => k.denote
  | .array k => Array k.denote

/-- Concrete arguments of a standalone call. A single parameter takes its ordinary
Lean value, and multiple parameters form a right-associated tuple in signature order. -/
abbrev ProcArgs : List Param → Type
  | [] => Unit
  | [p] => p.Input
  | p :: q :: ps => p.Input × ProcArgs (q :: ps)

def ProcArgs.uncons (p : Param) : (ps : List Param) → ProcArgs (p :: ps) → p.Input × ProcArgs ps
  | [], x => (x, ())
  | _ :: _, pair => pair

/-- Assemble one actual argument and the remaining arguments in the public calling convention. -/
def ProcArgs.cons (p : Param) : (ps : List Param) → p.Input → ProcArgs ps → ProcArgs (p :: ps)
  | [], x, _ => x
  | _ :: _, x, xs => (x, xs)

theorem ProcArgs.cons_uncons (p : Param) (ps : List Param) (xs : ProcArgs (p :: ps)) :
    cons p ps (uncons p ps xs).1 (uncons p ps xs).2 = xs := by cases ps <;> rfl

theorem ProcArgs.uncons_cons (p : Param) (ps : List Param) (x : p.Input) (xs : ProcArgs ps) :
    uncons p ps (cons p ps x xs) = (x, xs) := by cases ps <;> rfl

/-- Visit actual arguments and their declared types in procedure order. -/
def ProcArgs.foldl {α : Type} (step : α → (p : Param) → p.Input → α) :
    (ps : List Param) → ProcArgs ps → α → α
  | [], (), acc => acc
  | [p], x, acc => step acc p x
  | p :: q :: ps, (x, xs), acc => foldl step (q :: ps) xs (step acc p x)

theorem ProcArgs.foldl_cons {α : Type} (f : α → (p : Param) → p.Input → α) (p : Param)
    (ps : List Param) (xs : ProcArgs (p :: ps)) (start : α) :
    foldl f (p :: ps) xs start =
      foldl f ps (uncons p ps xs).2 (f start p (uncons p ps xs).1) := by
  cases ps <;> rfl

/-- Array lengths in dimension-slot order. Scalar parameters do not occupy a slot. -/
def ProcArgs.sizes (ps : List Param) (xs : ProcArgs ps) (initial : Array Nat := #[]) : Array Nat :=
  foldl (fun acc p => match p with
    | .base _ => fun _ => acc
    | .array _ => fun vs => acc.push vs.size) ps xs initial

/-- At a call site each array brings its own dimension, including a fixed local extent. -/
abbrev Call (E : Cde.Ty → Type) (result : Cde.Scalar) : List Param → Type
  | [] => E (.scalar result)
  | .base k :: ps => E (.scalar k) → Call E result ps
  | .array k :: ps => {n : Cde.Dim} → E (.array n (.scalar k)) → Call E result ps

/-- A module retains the type of each definition alongside its chosen name. -/
structure Entry (S : List Param → Cde.Scalar → Type) where
  name : String
  {params : List Param}
  {result : Cde.Scalar}
  symbol : S params result

end CdeTop

/-- The operations visible while constructing a procedure. Symbols can be called at their
declared signatures. The runner owns their creation and the outcome of linking. -/
structure CdeTop.Operations extends Cde where
  /-- Inputs, scalar result and optional final writable array. Only procedures without
  a writable argument can appear in expression calls. -/
  Proc : List CdeTop.Param → Cde.Scalar → (writable : Option Cde.Scalar := none) → Type
  /-- The result of interpreting a completed, named definition. -/
  Symbol : List CdeTop.Param → Cde.Scalar → Type
  /-- Finish binding the parameters and use the statement as the function body. -/
  procBody : {r : Cde.Scalar} → Stm .empty (.scalar r) → Proc [] r
  /-- Bind a scalar parameter for use in subsequent binders and the body. -/
  argBase : {k r : Cde.Scalar} → {ps : List CdeTop.Param} → {w : Option Cde.Scalar} → String →
    (Exp .empty (.scalar k) → Proc ps r w) → Proc (.base k :: ps) r w
  /-- Bind an array with its own dimension. Reads supply expressions. A write opens
  the caller's storage as a scoped place and finishes the argument list. -/
  argArray : {k r : Cde.Scalar} → (access : CdeTop.Access) → String →
    match access with
    | .read => ∀ {ps : List CdeTop.Param} {w : Option Cde.Scalar},
        ({n : Cde.Dim} → Exp .empty (.array n (.scalar k)) → Proc ps r w) → Proc (.array k :: ps) r w
    | .write => ({n : Cde.Dim} →
        let t := Cde.Ty.array n (.scalar k)
        Cde.Place Exp (.local t .empty) t → Stm (.local t .empty) (.scalar r)) → Proc [] r (some k)
  /-- Apply a supplied procedure in the caller's local scope. -/
  call : {ps : List CdeTop.Param} → {r : Cde.Scalar} → {σ : Cde.Region} →
    Symbol ps r → CdeTop.Call (Exp σ) r ps

instance : Coe CdeTop.Operations Cde := ⟨CdeTop.Operations.toCde⟩

/-- A runner adds module linking and export validation to the procedure operations. -/
structure CdeTop extends CdeTop.Operations where
  /-- Interpret a definition in the context of earlier declarations. -/
  bindProc : {ps : List CdeTop.Param} → {r : Cde.Scalar} → Array (CdeTop.Entry Symbol) →
    String → Proc ps r → Except String (Symbol ps r)
  /-- Check a selected entry against the definitions in this particular link. -/
  registered : {ps : List CdeTop.Param} → {r : Cde.Scalar} → Array (CdeTop.Entry Symbol) →
    String → Symbol ps r → Bool := fun {ps r} scope name _ =>
      scope.any fun e => e.name == name && e.params == ps && e.result == r
instance : Coe CdeTop CdeTop.Operations := ⟨CdeTop.toOperations⟩
instance : Coe CdeTop Cde := ⟨fun C => C.toCde⟩

namespace CdeTop

/-- Interpret a declaration against the definitions already linked in this module. -/
abbrev BindProc (C : CdeTop) := {ps : List Param} → {r : Cde.Scalar} →
  Array (Entry C.Symbol) → String → C.Proc ps r → Except String (C.Symbol ps r)

/-- A sequence of named definitions. The continuation receives the linked symbol.
Keeping the continuation suspended also lets an interpreter request just one body. -/
inductive Module (C : CdeTop) (α : Type) where
  | private result (value : α)
  | private declare {ps : List Param} {r : Cde.Scalar} (name : String) (proc : C.Proc ps r)
      (next : C.Symbol ps r → Module C α)

private def Module.andThen {C : CdeTop} {α β : Type} (next : α → Module C β) :
    Module C α → Module C β
  | .result a => next a
  | .declare n p k => .declare n p fun f => (k f).andThen next

instance {C : CdeTop} : Monad (Module C) where
  pure := .result
  bind m f := m.andThen f

/-- Use a declaration interpreter for this traversal. A nested `Module.run` starts a fresh link. -/
def Module.linkWith {C : CdeTop} {α : Type} (m : Module C α) (link : BindProc C) :
    Except String (α × Array (Entry C.Symbol)) :=
  visit m #[]
where
  visit : Module C α → Array (Entry C.Symbol) → Except String (α × Array (Entry C.Symbol))
    | .result a, scope => pure (a, scope)
    | .declare name proc next, scope => do
      if scope.any (·.name == name) then throw s!"Duplicate procedure name '{name}'"
      let f ← link scope name proc
      visit (next f) (scope.push ⟨name, f⟩)

/-- Specialize a previously linked definition in a new invocation frame. Earlier
symbols are supplied at their declared types. Later definitions are never built. -/
def Module.procedureAfter {C : CdeTop} {α : Type} {ps : List Param} {r : Cde.Scalar}
    (m : Module C α) (earlier : Array (Entry C.Symbol)) (name : String) : Except String (C.Proc ps r) :=
  visit m 0
where
  visit : Module C α → Nat → Except String (C.Proc ps r)
    | .result _, _ => throw s!"Missing procedure '{name}'"
    | @Module.declare _ _ qs k n p next, i => do
      if let some e := earlier[i]? then
        if h : e.name = n ∧ e.params = qs ∧ e.result = k then
          return ← visit (next (h.2.1 ▸ h.2.2 ▸ e.symbol)) (i + 1)
      else if h : n = name ∧ qs = ps ∧ k = r then
        return h.2.1 ▸ h.2.2 ▸ p
      throw s!"Unexpected declaration '{n}' while specializing '{name}'"

/-- A typed reference returned by `define`. Applying it builds an object-language call. -/
structure Ref (C : CdeTop) (ps : List Param) (r : Cde.Scalar) where
  private mk ::
  name : String
  symbol : C.Symbol ps r

variable {C : CdeTop} {ps : List Param} {r : Cde.Scalar}

/-- A selected procedure entry must be registered. Containers check their elements
and custom export records can check their fields with the product instance. -/
class CheckExport (C : CdeTop) (α : Type) where
  check : Array (Entry C.Symbol) → α → Except String Unit

instance (priority := low) {α : Type} : CheckExport C α := ⟨fun _ _ => pure ()⟩

instance : CheckExport C (Entry (no_index C.Symbol)) where
  check scope e := unless C.registered scope e.name e.symbol do
    throw s!"Entry point '{e.name}' is outside its module"

instance : CheckExport C (Ref C ps r) where
  check scope f := CheckExport.check (C := C) scope (⟨f.name, f.symbol⟩ : Entry C.Symbol)

/-- A concrete interpreter may unfold `C.Symbol` to its own type before instance search. -/
instance (priority := low+1) : CheckExport C (no_index (C.Symbol ps r)) where
  check scope f := unless scope.any (fun e => C.registered scope e.name f) do
    throw "Exported procedure symbol is outside its module"

instance {α β : Type} [CheckExport C α] [CheckExport C β] : CheckExport C (α × β) where
  check scope pair := do
    CheckExport.check (C := C) scope pair.1
    CheckExport.check (C := C) scope pair.2

private abbrev checkEach {ρ α : Type} [ForM (Except String) ρ α] [CheckExport C α] : CheckExport C ρ where
  check scope xs := ForM.forM xs (CheckExport.check (C := C) scope)

instance {α : Type} [CheckExport C α] : CheckExport C (Option α) := checkEach
instance {α : Type} [CheckExport C α] : CheckExport C (List α) := checkEach
instance {α : Type} [CheckExport C α] : CheckExport C (Array α) := checkEach
instance {α : Type} {n : Nat} [CheckExport C α] : CheckExport C (Vector α n) := checkEach

instance {α β : Type} [CheckExport C α] [CheckExport C β] : CheckExport C (Sum α β) where
  check scope := Sum.elim (CheckExport.check (C := C) scope) (CheckExport.check (C := C) scope)

instance {ε α : Type} [CheckExport C ε] [CheckExport C α] : CheckExport C (Except ε α) where
  check scope
    | .error e => CheckExport.check (C := C) scope e
    | .ok a => CheckExport.check (C := C) scope a

/-- Resolve a module's exports together with their definitions in declaration order. -/
def Module.link {α : Type} (m : Module C α) [CheckExport C α] :
    Except String (α × Array (Entry C.Symbol)) := do
  let (value, scope) ← m.linkWith @C.bindProc
  CheckExport.check (C := C) scope value
  return (value, scope)

/-- Evaluate the builder and return its selected exports. -/
def Module.run {α : Type} (m : Module C α) [CheckExport C α] : Except String α :=
  m.link.map Prod.fst

/-- Apply a reference in the current expression scope. With zero parameters this is the call. -/
abbrev Ref.invoke (f : Ref C ps r) {σ : Cde.Region} : Call (C.Exp σ) r ps :=
  C.call f.symbol

instance : CoeFun (Ref C ps r) (fun _ => {σ : Cde.Region} → Call (C.Exp σ) r ps) :=
  ⟨fun f {_} => f.invoke⟩

/-- Register one definition. Later kernels in the module can share the returned reference. -/
def define (C : CdeTop) (name : String) (proc : C.Proc ps r) : C.Module (Ref C ps r) :=
  .declare name proc fun f => pure ⟨name, f⟩

/-- Reuse an existing reference when specializing an interpreter with the same symbol type. -/
def Ref.reframe {D : CdeTop} (ref : Ref C ps r) (same : C.Symbol ps r = D.Symbol ps r) : Ref D ps r :=
  ⟨ref.name, same ▸ ref.symbol⟩

private theorem Module.visit_define_bind {α : Type} (C : CdeTop) (name : String) (p : C.Proc ps r)
    (k : Ref C ps r → C.Module α) (link : BindProc C) (scope : Array (Entry C.Symbol)) :
    Module.linkWith.visit @link (C.define name p >>= k) scope = (do
      if scope.any (·.name == name) then throw s!"Duplicate procedure name '{name}'"
      let f ← link scope name p
      Module.linkWith.visit @link (k ⟨name,f⟩) (scope.push ⟨name,f⟩)) := rfl

theorem Module.visit_define_next {α : Type} (C : CdeTop) (name : String) (p : C.Proc ps r)
    (k : Ref C ps r → C.Module α) (link : BindProc C) (scope : Array (Entry C.Symbol))
    (fresh : scope.any (·.name == name) = false) (f : Ref C ps r) (named : f.name = name)
    (bound : link scope name p = .ok f.symbol) :
    Module.linkWith.visit @link (C.define name p >>= k) scope =
      Module.linkWith.visit @link (k f) (scope.push ⟨name,f.symbol⟩) := by
  cases f
  subst name
  rw [Module.visit_define_bind]
  simp [fresh, bound, bind, Except.bind]

theorem Module.ref_of_binding (C : CdeTop) (name : String) (p : C.Proc ps r) (link : BindProc C)
    (scope : Array (Entry C.Symbol)) (fresh : scope.any (·.name == name) = false) {f : C.Symbol ps r}
    (bound : link scope name p = .ok f) : ∃ ref : Ref C ps r, ref.name = name ∧ ref.symbol = f ∧
      Module.linkWith.visit @link (C.define name p) scope = .ok (ref,scope.push ⟨name,f⟩) := by
  exact ⟨⟨name,f⟩,rfl,rfl,by simp [define,Module.linkWith.visit,fresh,bound,bind,Except.bind,pure,Except.pure]⟩

theorem Module.after_define_here {α : Type} (C : CdeTop) (name : String) (p : C.Proc ps r)
    (k : Ref C ps r → C.Module α) (scope : Array (Entry C.Symbol)) :
    Module.procedureAfter.visit (ps := ps) (r := r) scope name (C.define name p >>= k) scope.size = .ok p := by
  simp [define, Module.procedureAfter.visit, bind, Module.andThen, pure, Except.pure]

theorem Module.after_define_next {α : Type} {qs : List Param} {v : Cde.Scalar} (C : CdeTop)
    (name : String) (p : C.Proc ps r) (k : Ref C ps r → C.Module α) (earlier : Array (Entry C.Symbol))
    (i : Nat) (f : Ref C ps r) (named : f.name = name) (slot : earlier[i]? = some ⟨name,f.symbol⟩) (wanted : String) :
    Module.procedureAfter.visit (ps := qs) (r := v) earlier wanted (C.define name p >>= k) i =
      Module.procedureAfter.visit earlier wanted (k f) (i+1) := by
  cases f
  subst name
  simp [define, Module.procedureAfter.visit, bind, Module.andThen, pure, slot]

theorem Module.of_visit_define {α : Type} (C : CdeTop) (name : String) (p : C.Proc ps r)
    (k : Ref C ps r → C.Module α) (link : BindProc C) (scope : Array (Entry C.Symbol))
    {out : α} {all : Array (Entry C.Symbol)}
    (run : Module.linkWith.visit @link (C.define name p >>= k) scope = .ok (out,all)) :
    scope.any (·.name == name) = false ∧ ∃ f : Ref C ps r, f.name = name ∧ link scope name p = .ok f.symbol ∧
      Module.linkWith.visit @link (k f) (scope.push ⟨name,f.symbol⟩) = .ok (out,all) := by
  rw [Module.visit_define_bind] at run
  cases fresh : scope.any (·.name == name) with
  | true => simp [fresh,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at run
  | false =>
    simp only [fresh,Bool.false_eq_true,ite_false] at run
    cases bound : link scope name p with
    | error msg => simp [bound,bind,Except.bind] at run
    | ok f =>
      exact ⟨rfl,⟨name,f⟩,rfl,rfl,by simpa only [bound,bind,Except.bind] using run⟩

theorem Module.visit_extends {C : CdeTop} {α : Type} (m : C.Module α) (link : BindProc C)
    {scope final : Array (Entry C.Symbol)} {out : α} (run : Module.linkWith.visit @link m scope = .ok (out,final)) :
    ∃ tail, final = scope ++ tail := by
  induction m generalizing scope
  · cases run; exact ⟨#[],by simp⟩
  · rename_i name p next ih
    rw [Module.linkWith.visit] at run
    split at run <;> try solve | cases run
    cases h : link scope name p with
    | error msg => simp [h,bind,Except.bind] at run
    | ok f =>
      simp only [h,bind,Except.bind] at run
      obtain ⟨tail,eq⟩ := ih f run
      exact ⟨#[⟨name,f⟩] ++ tail,by rw [eq,← Array.append_assoc,Array.append_singleton]⟩

theorem linkWith_define (C : CdeTop) (name : String) (proc : C.Proc ps r) (link : BindProc C) :
    (C.define name proc).linkWith @link = (do
      let symbol ← link #[] name proc
      pure (⟨name, symbol⟩, #[⟨name, symbol⟩])) := by
  simp [define, Module.linkWith, Module.linkWith.visit, pure, Except.pure]

theorem procedureAfter_define (C : CdeTop) (name : String) (proc : C.Proc ps r) :
    (C.define name proc).procedureAfter (ps := ps) (r := r) #[] name = .ok proc := by
  simp [define, Module.procedureAfter, Module.procedureAfter.visit, pure, Except.pure]

theorem exists_of_bind_eq_ok {ε α β : Type} {a : Except ε α} {k : α → Except ε β} {v : β}
    (h : (a >>= k) = .ok v) : ∃ x, a = .ok x ∧ k x = .ok v := by
  cases a with
  | error _ => cases h
  | ok x => exact ⟨x, rfl, h⟩

end CdeTop
end LeanGen
