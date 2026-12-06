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

/-- Procedure construction shares the expression and statement interpreter of its kernel. -/
structure CdeTop extends Cde where
  /-- A procedure body with its remaining parameter binders. -/
  Proc : List CdeTop.Param → Cde.Scalar → Type
  /-- The result of interpreting a completed, named definition. -/
  Symbol : List CdeTop.Param → Cde.Scalar → Type
  /-- Finish binding the parameters and use the statement as the function body. -/
  procBody : {r : Cde.Scalar} → Stm Unit (.scalar r) → Proc [] r
  /-- Bind a scalar parameter for use in subsequent binders and the body. -/
  argBase : {k r : Cde.Scalar} → {ps : List CdeTop.Param} → String →
    (Exp Unit (.scalar k) → Proc ps r) → Proc (.base k :: ps) r
  /-- Bind a read-only array together with the dimension of this particular argument. -/
  argArray : {k r : Cde.Scalar} → {ps : List CdeTop.Param} → String →
    ({n : Cde.Dim} → Exp Unit (.array n (.scalar k)) → Proc ps r) → Proc (.array k :: ps) r
  /-- Interpret a definition in the context of earlier declarations. -/
  bindProc : {ps : List CdeTop.Param} → {r : Cde.Scalar} → Array (CdeTop.Entry Symbol) →
    String → Proc ps r → Except String (Symbol ps r)
  /-- Apply a named, scalar-returning procedure in the caller's local scope. -/
  call : {ps : List CdeTop.Param} → {r : Cde.Scalar} → {σ : Type} →
    Symbol ps r → CdeTop.Call (Exp σ) r ps

instance : Coe CdeTop Cde := ⟨CdeTop.toCde⟩

namespace CdeTop

/-- A sequence of named definitions. Only `define` extends the module's scope. -/
structure Module (C : CdeTop) (α : Type) where
  private mk ::
  private build : StateT (Array (Entry C.Symbol)) (Except String) α

instance {C : CdeTop} : Monad (Module C) where
  pure a := ⟨pure a⟩
  bind m f := ⟨m.build >>= fun a => (f a).build⟩

/-- Resolve a module's exports together with their definitions in declaration order. -/
def Module.link {C : CdeTop} {α : Type} (m : Module C α) :
    Except String (α × Array (Entry C.Symbol)) :=
  m.build.run #[]

/-- Evaluate the builder and return its selected exports. -/
def Module.run {C : CdeTop} {α : Type} (m : Module C α) : Except String α :=
  m.link.map Prod.fst

/-- A typed reference returned by `define`. Applying it builds an object-language call. -/
structure Ref (C : CdeTop) (ps : List Param) (r : Cde.Scalar) where
  private mk ::
  name : String
  symbol : C.Symbol ps r

variable {C : CdeTop} {ps : List Param} {r : Cde.Scalar}

/-- Apply a reference in the current expression scope. With zero parameters this is the call. -/
abbrev Ref.invoke (f : Ref C ps r) {σ : Type} : Call (C.Exp σ) r ps :=
  C.call f.symbol

instance : CoeFun (Ref C ps r) (fun _ => {σ : Type} → Call (C.Exp σ) r ps) :=
  ⟨fun f {_} => f.invoke⟩

/-- Register one definition. Later kernels in the module can share the returned reference. -/
def define (C : CdeTop) (name : String) (proc : C.Proc ps r) : C.Module (Ref C ps r) := ⟨fun scope => do
  if scope.any (·.name == name) then throw s!"Duplicate procedure name '{name}'"
  let symbol ← C.bindProc scope name proc
  return (⟨name, symbol⟩, scope.push { name, symbol })⟩

end CdeTop
end LeanGen
