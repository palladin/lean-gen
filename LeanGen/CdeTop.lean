import LeanGen.Cde

/-! Tagless-final, nonrecursive top-level procedures over scalars and read-only arrays. -/

set_option autoImplicit false

namespace LeanGen
namespace CdeTop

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
  /-- A procedure body with its remaining parameter binders. -/
  Proc : List CdeTop.Param → Cde.Scalar → Type
  /-- The result of interpreting a completed, named definition. -/
  Symbol : List CdeTop.Param → Cde.Scalar → Type
  /-- Finish binding the parameters and use the statement as the function body. -/
  procBody : {r : Cde.Scalar} → Stm .closed (.scalar r) → Proc [] r
  /-- Bind a scalar parameter for use in subsequent binders and the body. -/
  argBase : {k r : Cde.Scalar} → {ps : List CdeTop.Param} → String →
    (Exp .closed (.scalar k) → Proc ps r) → Proc (.base k :: ps) r
  /-- Bind a read-only array together with the dimension of this particular argument. -/
  argArray : {k r : Cde.Scalar} → {ps : List CdeTop.Param} → String →
    ({n : Cde.Dim} → Exp .closed (.array n (.scalar k)) → Proc ps r) → Proc (.array k :: ps) r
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
