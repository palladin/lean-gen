import LeanGen.CdeTop.Link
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

private abbrev Linked := CdeTop.Link.Symbol Function
private abbrev Definitions := Array (CdeTop.Entry Linked)

instance {ps : List CdeTop.Param} {r : Cde.Scalar} : CoeFun (Linked ps r) (fun _ => Function ps r) :=
  ⟨CdeTop.Link.Symbol.value⟩

private def matching {ps : List CdeTop.Param} {r : Cde.Scalar} (key : CdeTop.Link.Definition)
    (e : CdeTop.Entry Linked) : Option (Function ps r) :=
  if h : e.params = ps ∧ e.result = r then
    if e.symbol.definition == key then some (h.1 ▸ h.2 ▸ e.symbol.value) else none
  else none

/-- Replay of an already checked prefix reuses the linked symbols by position.
Separately obtained references still go through structural matching. -/
private def linkedAt {ps : List CdeTop.Param} {r : Cde.Scalar} (defs : Definitions)
    (slot : Nat) (name : String) : Except String (Linked ps r) := do
  if let some e := defs[slot]? then
    if h : e.name = name ∧ e.params = ps ∧ e.result = r then
      return h.2.1 ▸ h.2.2 ▸ e.symbol
  throw s!"Expected procedure '{name}' with its declared signature at position {slot}"

/-- Only array parameters consume dimension slots. The concrete frame interprets
each formal in the calling convention shared by the structural linker and C. -/
private abbrev target (env : Cde.Dim.Env) : CdeTop where
  toCde := backendWith env
  Proc := fun ps r => Nat → Proc r ps
  Symbol := Function
  procBody stmt _ := executeWith env stmt
  argBase _ next slot x := next (fun _ => .ok x) slot
  argArray {_ _ ps} _ next slot xs :=
    if h : xs.size = env slot then
      next (n := .param slot) (fun _ => .ok (xs.toVector.cast h)) (slot + 1)
    else failed (.invalidProcedure s!"Array length disagrees with dimension slot {slot}") ps
  bindProc {ps _} _ _ body := pure (suspend ps fun () => body 0)
  call {ps _ _} f := applyProc ps fun _ => .ok (enter ps f)

private def variables (env : Cde.Dim.Env) : CdeTop.Link.Variables (backendWith env) where
  input := fun _ => .error (.invalidProcedure "Unbound symbolic variable")
  address _ := fun _ => .error (.invalidProcedure "Unbound symbolic address")

private def resolve (env : Cde.Dim.Env) (callees : Definitions) : CdeTop.Link.Bind (target env) :=
  fun {ps _} _ key body => pure ((callees.findSome? (matching key)).getD (suspend ps fun () => body 0))

private abbrev frame (env : Cde.Dim.Env) (callees : Definitions := #[]) : CdeTop :=
  CdeTop.Link.top (target env) (variables env) (@resolve env callees)

/-- Collect the actual lengths before interpreting the body. Curried scalar parameters
remain in their original positions and each array gets its own slot. -/
private def withSizes {r : Cde.Scalar} (ps : List CdeTop.Param) (lengths : Array Nat)
    (body : Cde.Dim.Env → Proc r ps) : Proc r ps :=
  match ps with
  | [] => body fun i => lengths[i]?.getD 0
  | .base _ :: rest => fun x => withSizes rest lengths (fun env => body env x)
  | .array _ :: rest => fun xs => withSizes rest (lengths.push xs.size) (fun env => body env xs)

/-- Link a scalar-only body once. Specialize an array body when its arguments supply the extents. -/
private abbrev bindDefinition {Exports : CdeTop → Type}
    (program : (C : CdeTop) → C.Module (Exports C)) : CdeTop.BindProc (frame (fun _ => 0)) :=
  CdeTop.Link.bind (C := target (fun _ => 0)) fun {ps r} scope key body => do
    let specialize (env : Cde.Dim.Env) : Except String (Function ps r) := do
      let p ← (program (frame env scope)).procedureAfter (ps := ps) (r := r) scope key.name
      return suspend ps fun () => p.lower {} 0
    if ps.any (fun | .array _ => true | .base _ => false) then
      return suspend ps fun () => withSizes ps #[] fun env =>
        match specialize env with
        | .ok f => enter ps f
        | .error msg => failed (.invalidProcedure msg) ps
    if scope.isEmpty then return suspend ps fun () => body 0
    specialize (fun _ => 0)

private def linkDefinitions {Exports : CdeTop → Type}
    (program : (C : CdeTop) → C.Module (Exports C)) : Except String Definitions :=
  ((program (frame (fun _ => 0))).linkWith (@bindDefinition _ program)).map Prod.snd

/-- The typed exports of this builder under the semantic interpretation. -/
abbrev ModuleExports {Exports : CdeTop → Type} (program : (C : CdeTop) → C.Module (Exports C)) :=
  Exports (frame (fun _ => 0) ((linkDefinitions program).toOption.getD #[]))

/-- Interpret a module and return its exports as curried Lean functions. -/
def runModule {Exports : CdeTop → Type} (program : (C : CdeTop) → C.Module (Exports C))
    [CdeTop.CheckExport (frame (fun _ => 0) ((linkDefinitions program).toOption.getD #[]))
      (ModuleExports program)] : Except String (ModuleExports program) := do
  let linked := linkDefinitions program
  let _ ← linked
  -- The builder can also select a separately obtained reference to a registered definition.
  let defs := linked.toOption.getD #[]
  let (result, scope) ← (program (frame (fun _ => 0) defs)).linkWith (fun scope name _ => linkedAt defs scope.size name)
  CdeTop.CheckExport.check (C := frame (fun _ => 0) defs) scope result
  return result

/-- Interpret one standalone named procedure through the same module runner. -/
def runProc {ps : List CdeTop.Param} {r : Cde.Scalar} (name : String)
    (p : (C : CdeTop) → C.Proc ps r) : Except String (Function ps r) :=
  let program (C : CdeTop) := C.define name (p C)
  (runModule (Exports := fun C => CdeTop.Ref C ps r) program).map (·.symbol.value)

end LeanGen.Semantics
