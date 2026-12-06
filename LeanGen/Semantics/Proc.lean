import LeanGen.CdeTop
import LeanGen.Semantics

set_option autoImplicit false

namespace LeanGen.Semantics

/-- Curried semantic functions take ordinary Lean values and return the kernel's result. -/
abbrev Proc (r : Cde.Scalar) : List CdeTop.Param → Type
  | [] => Except Fault r.denote
  | p :: ps => p.Input → Proc r ps

/-- A named zero-argument function takes `()` in Lean. Linking its definition leaves its
body suspended, just as linking a function with parameters does. -/
abbrev Function (ps : List CdeTop.Param) (r : Cde.Scalar) : Type :=
  match ps with
  | [] => Unit → Except Fault r.denote
  | p :: rest => p.Input → Proc r rest

private def suspend {r : Cde.Scalar} (ps : List CdeTop.Param) (body : Unit → Proc r ps) :
    Function ps r :=
  match ps with
  | [] => body
  | _ :: _ => fun x => body () x

private def enter {r : Cde.Scalar} (ps : List CdeTop.Param) (f : Function ps r) : Proc r ps :=
  match ps with
  | [] => f ()
  | _ :: _ => f

private def applyProc {env : Cde.Dim.Env} {σ : Type} {r : Cde.Scalar} (ps : List CdeTop.Param)
    (callee : σ → Except Fault (Proc r ps)) : CdeTop.Call (ExpIn env σ) r ps :=
  match ps with
  | [] => fun s => do (← callee s)
  | .base _ :: rest => fun x => applyProc rest fun s => do return (← callee s) (← x s)
  | .array _ :: rest => fun x => applyProc rest fun s => do return (← callee s) (← x s).toArray

private def failed {r : Cde.Scalar} (fault : Fault) : (ps : List CdeTop.Param) → Proc r ps
  | [] => .error fault
  | _ :: ps => fun _ => failed fault ps

private abbrev Definitions := Array (CdeTop.Entry Function)
private abbrev Bind := {ps : List CdeTop.Param} → {r : Cde.Scalar} →
  Definitions → String → Function ps r → Except String (Function ps r)

private def lookup {ps : List CdeTop.Param} {r : Cde.Scalar} (defs : Definitions)
    (slot : Nat) (name : String) : Except String (Function ps r) := do
  if let some e := defs[slot]? then
    if h : e.name = name ∧ e.params = ps ∧ e.result = r then
      return h.2.1 ▸ h.2.2 ▸ e.symbol
  throw s!"Expected procedure '{name}' with its declared signature at position {slot}"

/-- In both interpreters an array formal has dimension `.param slot`. Only arrays consume
dimension slots. The environment supplies the corresponding vector and finite-index bounds. -/
private abbrev frame (env : Cde.Dim.Env) (bindDef : Bind) : CdeTop where
  toCde := backendWith env
  Proc := fun ps r => Nat → Proc r ps
  Symbol := Function
  procBody stmt _ := executeWith env stmt
  argBase _ next slot x := next (fun _ => .ok x) slot
  argArray {_ _ ps} _ next slot xs :=
    if h : xs.size = env slot then
      next (n := .param slot) (fun _ => .ok (xs.toVector.cast h)) (slot + 1)
    else failed (.invalidProcedure s!"Array length disagrees with dimension slot {slot}") ps
  bindProc {ps _} scope name body := bindDef scope name (suspend ps fun () => body 0)
  call {ps _ _} f := applyProc ps fun _ => .ok (enter ps f)

/-- Collect the actual lengths before interpreting the body. Curried scalar parameters
remain in their original positions and each array gets its own slot. -/
private def withSizes {r : Cde.Scalar} (ps : List CdeTop.Param) (lengths : Array Nat)
    (body : Cde.Dim.Env → Proc r ps) : Proc r ps :=
  match ps with
  | [] => body fun i => lengths[i]?.getD 0
  | .base _ :: rest => fun x => withSizes rest lengths (fun env => body env x)
  | .array _ :: rest => fun xs => withSizes rest (lengths.push xs.size) (fun env => body env xs)

/-- During a call, keep the already linked callees. Interpret the requested definition in
its own dimension environment, even when it receives a caller's arrays in a different order. -/
private def inFrame (earlier : Definitions) : Bind := fun scope name body =>
  if scope.size < earlier.size then lookup earlier scope.size name else .ok body

/-- The semantic procedure interpreter for a module builder. Scalar-only procedures use
their closed body directly. Each array procedure binds its actual extents at application. -/
private abbrev moduleBackend {Exports : CdeTop → Type}
    (program : (C : CdeTop) → C.Module (Exports C)) : CdeTop :=
  frame (fun _ => 0) fun {ps _} scope name body =>
    if ps.any (fun | .array _ => true | .base _ => false) then
      .ok <| suspend ps fun () => withSizes ps #[] fun env =>
        let specialized := (program (frame env (inFrame scope))).link >>= fun (_, defs) =>
          lookup defs scope.size name
        match specialized with
        | .ok f => enter ps f
        | .error msg => failed (.invalidProcedure msg) ps
    else .ok body

/-- The typed exports of this builder under the semantic interpretation. -/
abbrev ModuleExports {Exports : CdeTop → Type} (program : (C : CdeTop) → C.Module (Exports C)) :=
  Exports (moduleBackend program)

/-- Interpret a module and return its exports as curried Lean functions. -/
def runModule {Exports : CdeTop → Type} (program : (C : CdeTop) → C.Module (Exports C)) :
    Except String (ModuleExports program) :=
  (program (moduleBackend program)).run

/-- Interpret one standalone named procedure through the same module runner. -/
def runProc {ps : List CdeTop.Param} {r : Cde.Scalar} (name : String)
    (p : (C : CdeTop) → C.Proc ps r) : Except String (Function ps r) :=
  let program (C : CdeTop) := C.define name (p C)
  (runModule (Exports := fun C => CdeTop.Ref C ps r) program).map (·.symbol)

end LeanGen.Semantics
