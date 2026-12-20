import LeanGen.CdeTop.Projection
import LeanGen.CdeTop.Uniform
import LeanGen.Semantics

set_option autoImplicit false

namespace LeanGen.Semantics

/-- Curried semantic functions take ordinary Lean values and return the kernel's result. -/
abbrev Proc (r : Cde.Scalar) (ps : List CdeTop.Param) (w : Option Cde.Scalar := none) : Type :=
  match ps with
  | [] => match w with
    | none => Except Fault r.denote
    | some k => Array k.denote → Except Fault (r.denote × Array k.denote)
  | p :: rest => p.Input → Proc r rest w

/-- A named zero-argument function takes `()` in Lean. Linking its definition leaves its
body suspended, just as linking a function with parameters does. -/
abbrev Function (ps : List CdeTop.Param) (r : Cde.Scalar) : Type :=
  match ps with
  | [] => Unit → Except Fault r.denote
  | p :: rest => p.Input → Proc r rest

/-- Apply concrete arguments to a curried semantic procedure in declaration order. -/
def applyInputs {r : Cde.Scalar} : (ps : List CdeTop.Param) → Function ps r →
    CdeTop.ProcArgs ps → Except Fault r.denote
  | [], f, () => f ()
  | [_], f, x => f x
  | _ :: q :: ps, f, (x, xs) => applyInputs (q :: ps) (f x) xs

private def suspend {r : Cde.Scalar} (ps : List CdeTop.Param) (body : Unit → Proc r ps) :
    Function ps r :=
  match ps with
  | [] => body
  | _ :: _ => fun x => body () x

def enter {r : Cde.Scalar} (ps : List CdeTop.Param) (f : Function ps r) : Proc r ps :=
  match ps with
  | [] => f ()
  | _ :: _ => f

private def applyProcWith (memory : Type) {env : Cde.Dim.Env} {σ : Type} {r : Cde.Scalar}
    (ps : List CdeTop.Param)
    (callee : σ → Except Fault (Proc r ps)) : CdeTop.Call (ExpWith env memory σ) r ps :=
  match ps with
  | [] => fun s => do (← callee s)
  | .base _ :: rest => fun x => applyProcWith memory rest fun s => do return (← callee s) (← x s)
  | .array _ :: rest => fun x => applyProcWith memory rest fun s => do return (← callee s) (← x s).toArray

abbrev applyProc {env : Cde.Dim.Env} {σ : Type} {r : Cde.Scalar} (ps : List CdeTop.Param)
    (callee : σ → Except Fault (Proc r ps)) : CdeTop.Call (ExpIn env σ) r ps :=
  applyProcWith Unit ps callee

private def failed {r : Cde.Scalar} (fault : Fault) (ps : List CdeTop.Param)
    (w : Option Cde.Scalar := none) : Proc r ps w :=
  match ps, w with
  | [], none => .error fault
  | [], some _ => fun _ => .error fault
  | _ :: rest, w => fun _ => failed fault rest w

abbrev Linked := CdeTop.Link.Symbol Function
abbrev Definitions := Array (CdeTop.Entry Linked)

instance {ps : List CdeTop.Param} {r : Cde.Scalar} : CoeFun (Linked ps r) (fun _ => Function ps r) :=
  ⟨CdeTop.Link.Symbol.value⟩

private def matching {ps : List CdeTop.Param} {r : Cde.Scalar} (key : CdeTop.Link.Definition)
    (e : CdeTop.Entry Linked) : Option (Function ps r) :=
  if h : e.params = ps ∧ e.result = r then
    if e.symbol.definition == key then some (h.1 ▸ h.2 ▸ e.symbol.value) else none
  else none

/-- Replay of an already checked prefix reuses the linked symbols by position.
Separately obtained references still go through structural matching. -/
def linkedAt {ps : List CdeTop.Param} {r : Cde.Scalar} (defs : Definitions)
    (slot : Nat) (name : String) : Except String (Linked ps r) := do
  if let some e := defs[slot]? then
    if h : e.name = name ∧ e.params = ps ∧ e.result = r then
      return h.2.1 ▸ h.2.2 ▸ e.symbol
  throw s!"Expected procedure '{name}' with its declared signature at position {slot}"

theorem linkedAt_of_index {ps : List CdeTop.Param} {r : Cde.Scalar} {defs : Definitions}
    {slot : Nat} {name : String} {f : Linked ps r} (atSlot : defs[slot]? = some ⟨name,f⟩) :
    linkedAt defs slot name = .ok f := by simp [linkedAt,atSlot,pure,Except.pure]

/-- Array parameters consume dimension slots in declaration order. Scalar parameters
leave the next slot available for the following array. -/
private abbrev targetWith (env : Cde.Dim.Env) {memory : Type} (initial : memory) : CdeTop where
  toCde := backendWith env memory
  Proc ps r w := Nat → Proc r ps w
  Symbol := Function
  procBody stmt _ := executeWith env stmt initial
  argBase _ next slot x := next (fun _ => .ok x) slot
  argArray mode _ := match mode with
    | .read => fun {ps w} next slot xs =>
      if h : xs.size = env slot then
        next (n := .param slot) (fun _ => .ok (xs.toVector.cast h)) (slot + 1)
      else failed (.invalidProcedure s!"Array length disagrees with dimension slot {slot}") ps w
    | .write => fun body slot xs =>
      if h : xs.size = env slot then
        let stmt := body (n := .param slot) (.here (fun _ => .ok Cde.Location.fst))
        (stmt (xs.toVector.cast h, initial)).map fun (v, ys, _) => (v, ys.toArray)
      else .error (.invalidProcedure s!"Array length disagrees with dimension slot {slot}")
  bindProc {ps _} _ _ body := pure (suspend ps fun () => body 0)
  call {ps _ _} f := applyProcWith memory ps fun _ => .ok (enter ps f)

private abbrev target (env : Cde.Dim.Env) := targetWith env ()

private def variables (env : Cde.Dim.Env) : CdeTop.Link.Variables (backendWith env) where
  input := fun _ => .error (.invalidProcedure "Unbound symbolic variable")
  address _ := fun _ => .error (.invalidProcedure "Unbound symbolic address")

private def resolve (env : Cde.Dim.Env) (callees : Definitions) : CdeTop.Link.Bind (target env) :=
  fun {ps _} _ key body => pure ((callees.findSome? (matching key)).getD (suspend ps fun () => body 0))

private abbrev frame (env : Cde.Dim.Env) (callees : Definitions := #[]) : CdeTop :=
  CdeTop.Link.top (target env) (variables env) (@resolve env callees)

abbrev moduleFrame (env : Cde.Dim.Env) (earlier : Definitions := #[]) := frame env earlier

/-- Collect the actual lengths before interpreting the body. Curried scalar parameters
remain in their original positions and each array gets its own slot. -/
private def withSizes {r : Cde.Scalar} {w : Option Cde.Scalar} (ps : List CdeTop.Param)
    (lengths : Array Nat) (body : Cde.Dim.Env → Proc r ps w) : Proc r ps w :=
  match ps, w with
  | [], none => body fun i => lengths[i]?.getD 0
  | [], some _ => fun xs => body (fun i => (lengths.push xs.size)[i]?.getD 0) xs
  | .base _ :: rest, _ => fun x => withSizes rest lengths (fun env => body env x)
  | .array _ :: rest, _ => fun xs => withSizes rest (lengths.push xs.size) (fun env => body env xs)

/-- Link a scalar-only body once. Specialize an array body when its arguments supply the extents. -/
abbrev bindDefinition {Exports : CdeTop → Type}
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

/-- Link definitions in declaration order before resolving the selected exports. -/
def linkDefinitions {Exports : CdeTop → Type}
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

/-- A writable entry always has at least the buffer argument, even with no other inputs. -/
abbrev EntryPoint (ps : List CdeTop.Param) (r : Cde.Scalar) : Option Cde.Scalar → Type
  | none => Function ps r
  | some k => Proc r ps (some k)

/-- Interpret a standalone procedure. Only read-only procedures may be linked as callees. -/
def runProc {ps : List CdeTop.Param} {r : Cde.Scalar} {w : Option Cde.Scalar} (name : String)
    (p : (C : CdeTop) → C.Proc ps r w) : Except String (EntryPoint ps r w) :=
  match w with
  | none =>
    let program (C : CdeTop) := C.define name (p C)
    (runModule (Exports := fun C => CdeTop.Ref C ps r) program).map (·.symbol.value)
  | some k => do
    CdeTop.Link.validate (fun _ => false) name (ps ++ [.array k]) r (p (frame (fun _ => 0))).describe
    return withSizes ps #[] fun env => (p (frame env)).lower {} 0

/-- Selecting the sole definition recovers the function produced by the semantic linker. -/
theorem runProc_of_linked {ps : List CdeTop.Param} {r : Cde.Scalar} {name : String}
    {p : (C : CdeTop) → C.Proc ps r} {f : CdeTop.Link.Symbol Function ps r}
    (linked : linkDefinitions (Exports := fun C => CdeTop.Ref C ps r)
      (fun C => C.define name (p C)) = .ok #[⟨name, f⟩])
    (named : f.definition.name = name) : runProc name p = .ok f.value := by
  subst name
  have first : linkedAt #[⟨f.definition.name, f⟩] 0 f.definition.name = .ok f := by
    simp [linkedAt, pure, Except.pure]
  unfold runProc runModule
  simp only [linked, Except.toOption, Option.getD, CdeTop.linkWith_define, Array.size_empty, first,
    bind, Except.bind, pure, Except.pure]
  have registered := CdeTop.Link.registered_singleton (B := target (fun _ => 0))
    (vars := variables (fun _ => 0)) (link := @resolve (fun _ => 0) #[⟨f.definition.name, f⟩]) f
  dsimp only [CdeTop.CheckExport.check]
  rw [ite_eq_left registered]
  rfl

/-- Interpret a uniform standalone kernel with the same curried calling convention. -/
def runKernel {ps : List CdeTop.Param} {r : Cde.Scalar} (name : String)
    (kernel : CdeTop.Kernel ps r) : Except String (Function ps r) :=
  runProc name fun C => kernel C

/-- The procedure body seen when the semantic runner specializes a standalone kernel
to the array lengths of an invocation. -/
def describeKernel {ps : List CdeTop.Param} {r : Cde.Scalar} (p : CdeTop.Kernel ps r)
    (env : Cde.Dim.Env) (s : CdeTop.Link.Scope) : CdeTop.Link.Term :=
  (p (frame env)).describe s

private theorem enter_suspend {r : Cde.Scalar} (ps : List CdeTop.Param) (body : Unit → Proc r ps) :
    enter ps (suspend ps body) = body () := by cases ps <;> rfl

/-- Specialize a procedure to the extents of its actual array arguments. -/
def procedureFunction {ps : List CdeTop.Param} {r : Cde.Scalar} (body : Cde.Dim.Env → Proc r ps) : Function ps r :=
  if ps.any (fun | .array _ => true | .base _ => false) then
    suspend ps fun () => withSizes ps #[] body
  else suspend ps fun () => body (fun _ => 0)

def kernelFunction {ps : List CdeTop.Param} {r : Cde.Scalar} (p : CdeTop.Kernel ps r) : Function ps r :=
  procedureFunction fun env => p (target env) 0

def applyBody {r : Cde.Scalar} (ps : List CdeTop.Param) (f : Proc r ps) (xs : CdeTop.ProcArgs ps) :=
  applyInputs ps (suspend ps fun () => f) xs

theorem applyBody_enter {r : Cde.Scalar} (ps : List CdeTop.Param) (f : Function ps r) (xs : CdeTop.ProcArgs ps) :
    applyBody ps (enter ps f) xs = applyInputs ps f xs := by cases ps <;> rfl

theorem applyBody_cons {r : Cde.Scalar} (p : CdeTop.Param) (ps : List CdeTop.Param)
    (f : Proc r (p :: ps)) (xs : CdeTop.ProcArgs (p :: ps)) :
    applyBody (p :: ps) f xs =
      applyBody ps (f (CdeTop.ProcArgs.uncons p ps xs).1) (CdeTop.ProcArgs.uncons p ps xs).2 := by
  cases ps with
  | nil => rfl
  | cons q qs => cases qs <;> rfl

/-- Use a caller-supplied initial state for semantic handlers. Each procedure starts
with this state. Expressions and pure procedure calls still return only their values. -/
abbrev kernelOperationsWith (env : Cde.Dim.Env) {memory : Type} (initial : memory) :=
  (targetWith env initial).toOperations

/-- The source interpreter underneath the validated standalone procedure. -/
abbrev kernelOperations (env : Cde.Dim.Env) := (target env).toOperations

/-- Borrow the input as a scoped array and return the scalar and final buffer together. -/
def runMutArray {k r : Cde.Scalar} (p : CdeTop.MutArrayKernel k r) (xs : Array k.denote) :
    Except Fault (r.denote × Array k.denote) :=
  let env : Cde.Dim.Env := fun i => if i = 0 then xs.size else 0
  let t := Cde.Ty.array (.param 0) (.scalar k)
  let stmt := p.body (backendWith env) (n := .param 0) (σ := .local t .empty)
    (.here (fun _ => .ok Cde.Location.fst))
  (stmt (xs.toVector, ())).map fun (v, ys, _) => (v, ys.toArray)

/-- The standalone interpreter agrees with the in-place evaluator on the one-buffer signature. -/
theorem runProc_mutArray {k r : Cde.Scalar} {p : CdeTop.MutArrayKernel k r} {name : String}
    {f : Proc r [] (some k)} (ok : runProc name p.proc = .ok f) : f = runMutArray p := by
  unfold runProc at ok
  obtain ⟨_, _, out⟩ := CdeTop.exists_of_bind_eq_ok ok
  cases out
  funext xs
  let env : Cde.Dim.Env := fun i => if i = 0 then xs.size else 0
  have eq : (fun i => (#[].push xs.size)[i]?.getD 0) = env := by
    funext i
    cases i with
    | zero => rfl
    | succ i => simp [env]
  change (p.proc (frame _)).lower {} 0 xs = _
  rw [eq]
  let scope : CdeTop.Link.Scope := {level := 1, arrays := 1}
  let σ := Cde.Region.local (.array (.param 0) (.scalar k)) .empty
  let x : (target env).Exp σ (.ptr (.array (.param 0) (.scalar k)) σ) :=
    fun _ => .ok Cde.Location.fst
  change (if h : xs.size = env 0 then
    (((p.body (frame env) (.here (CdeTop.Link.bound 0 x))).lower scope)
      (xs.toVector.cast h, ())).map (fun (v, ys, _) => (v, ys.toArray))
    else .error _) = _
  rw [dite_eq_left (show xs.size = env 0 from rfl)]
  rw [CdeTop.Link.lower_mutArrayBody p (target env) (variables env) (@resolve env #[])]
  rfl

theorem kernel_argArray {env : Cde.Dim.Env} {k r : Cde.Scalar} {ps : List CdeTop.Param}
    (hint : String) (next : {n : Cde.Dim} → (kernelOperations env).Exp .empty (.array n (.scalar k)) →
      (kernelOperations env).Proc ps r) (slot : Nat) (xs : Array k.denote) (length : xs.size = env slot) :
    ((kernelOperations env).argArray .read hint @next) slot xs =
      next (n := .param slot) (fun _ => .ok (xs.toVector.cast length)) (slot+1) := by
  change (if h : xs.size = env slot then _ else _) = _
  rw [dite_eq_left length]

private theorem apply_withSizes {r : Cde.Scalar} : (ps : List CdeTop.Param) → (xs : CdeTop.ProcArgs ps) →
    (lengths : Array Nat) → (body : Cde.Dim.Env → Proc r ps) →
    applyBody ps (withSizes ps lengths body) xs =
      applyBody ps (body fun i => (CdeTop.ProcArgs.sizes ps xs lengths)[i]?.getD 0) xs
  | [], (), _, _ => rfl
  | [p], _, _, _ => by cases p <;> rfl
  | .base _ :: q :: ps, (x, xs), lengths, body =>
    apply_withSizes (q :: ps) xs lengths (fun env => body env x)
  | .array _ :: q :: ps, (x, xs), lengths, body =>
    apply_withSizes (q :: ps) xs (lengths.push x.size) (fun env => body env x)

private theorem sizes_without_arrays : (ps : List CdeTop.Param) → (xs : CdeTop.ProcArgs ps) →
    ps.any (fun | .array _ => true | .base _ => false) = false → CdeTop.ProcArgs.sizes ps xs = #[]
  | [], (), _ => rfl
  | [.base _], _, _ => rfl
  | [.array _], _, h => by contradiction
  | .array _ :: _ :: _, _, h => by contradiction
  | .base _ :: q :: ps, (_, xs), h => sizes_without_arrays (q :: ps) xs h

/-- Evaluate the underlying source operations with dimensions read from the actual
arguments. This applies to every mixture of scalar and read-only array parameters. -/
def evalKernel {ps : List CdeTop.Param} {r : Cde.Scalar} (p : CdeTop.Kernel ps r) (xs : CdeTop.ProcArgs ps) :
    Except Fault r.denote :=
  let env := fun i => (CdeTop.ProcArgs.sizes ps xs)[i]?.getD 0
  applyBody ps (p (target env) 0) xs

theorem applyInputs_procedureFunction {ps : List CdeTop.Param} {r : Cde.Scalar}
    (body : Cde.Dim.Env → Proc r ps) (xs : CdeTop.ProcArgs ps) :
    applyInputs ps (procedureFunction body) xs =
      applyBody ps (body fun i => (CdeTop.ProcArgs.sizes ps xs)[i]?.getD 0) xs := by
  unfold procedureFunction
  split
  · exact apply_withSizes ps xs #[] _
  · rename_i noArrays
    rw [sizes_without_arrays ps xs (Bool.eq_false_iff.mpr noArrays)]
    rfl

theorem applyInputs_kernelFunction {ps : List CdeTop.Param} {r : Cde.Scalar} (p : CdeTop.Kernel ps r)
    (xs : CdeTop.ProcArgs ps) : applyInputs ps (kernelFunction p) xs = evalKernel p xs :=
  applyInputs_procedureFunction _ xs

theorem runKernel_of_validate {ps : List CdeTop.Param} {r : Cde.Scalar} (name : String) (p : CdeTop.Kernel ps r)
    (checked : CdeTop.Link.validate (fun _ => false) name ps r (describeKernel p (fun _ => 0)) = .ok ()) :
    runKernel name p = .ok (kernelFunction p) := by
  let program (C : CdeTop) := C.define name (p C)
  have project (env : Cde.Dim.Env) : (p (frame env)).lower {} = p (target env) :=
    CdeTop.Link.lower_kernel p (target env) (variables env) (@resolve env #[]) {}
  have located (env : Cde.Dim.Env) : (program (frame env)).procedureAfter (ps := ps) (r := r)
      #[] name = .ok (p (frame env)) := CdeTop.procedureAfter_define _ _ _
  have first : ∃ f, bindDefinition (Exports := fun C => CdeTop.Ref C ps r) program #[] name
      (p (frame (fun _ => 0))) = .ok f ∧ f.value = kernelFunction p ∧ f.definition.name = name := by
    apply CdeTop.Link.bind_of_validate (C := target (fun _ => 0)) (scope := #[]) (name := name)
      (proc := p (frame (fun _ => 0)))
    · rw [CdeTop.Link.contains_empty]
      exact checked
    · dsimp only [kernelFunction,procedureFunction]
      split
      · simp only [located, bind, Except.bind, pure, Except.pure, enter_suspend, project]
      · rw [project]
        rfl
  obtain ⟨f, bound, value, named⟩ := first
  unfold runKernel
  rw [← value]
  apply runProc_of_linked (named := named)
  change linkDefinitions program = _
  unfold linkDefinitions
  rw [show program (frame (fun _ => 0)) = (frame (fun _ => 0)).define name (p (frame (fun _ => 0))) from rfl,
    CdeTop.linkWith_define, bound]
  rfl

theorem describeKernel_eq {ps : List CdeTop.Param} {r : Cde.Scalar} (p : CdeTop.Kernel ps r)
    (env : Cde.Dim.Env) {B : CdeTop} {vars : CdeTop.Link.Variables B.toCde} {link : CdeTop.Link.Bind B}
    (s : CdeTop.Link.Scope) :
    describeKernel p env s = (p (CdeTop.Link.top B vars @link)).describe s :=
  CdeTop.Link.uniform_same_description (A := target env) (B := B) p.is_uniform
    (variables env) vars (@resolve env #[]) @link s

open CdeTop (OpenKernel Symbols Prototype Declared)

theorem describeOpen_eq {scope : List Prototype} {ps : List CdeTop.Param} {r : Cde.Scalar}
    (p : OpenKernel scope ps r) {B : CdeTop} {vars : CdeTop.Link.Variables B.toCde} {link : CdeTop.Link.Bind B}
    (left : Symbols Linked scope) (right : Symbols (CdeTop.Link.Symbol B.Symbol) scope)
    (same : ∀ {q} (i : Declared scope q), (left i).definition = (right i).definition)
    (s : CdeTop.Link.Scope) :
    (p.build (moduleFrame (fun _ => 0)) left).describe s =
      (p.build (CdeTop.Link.top B vars @link) right).describe s :=
  CdeTop.Link.open_same_description p (A := target (fun _ => 0)) (B := B) (va := variables _)
    (ia := @resolve _ #[]) (vb := vars) (ib := @link) @left @right same s

/-- Direct interpretation of one definition with the semantic functions of its earlier callees. -/
def openFunction {scope : List Prototype} {ps : List CdeTop.Param} {r : Cde.Scalar}
    (p : OpenKernel scope ps r) (previous : Symbols Linked scope) : Function ps r :=
  procedureFunction fun env => p.build (kernelOperations env) (fun {_} i => (previous i).value) 0

/-- The ordinary semantic linker recovers this same direct function. Replay locates the
body under each actual dimension environment and supplies precisely the preceding symbols. -/
theorem bindDefinition_open {Exports : CdeTop → Type} (program : (C : CdeTop) → C.Module (Exports C))
    {scope : List Prototype} {ps : List CdeTop.Param} {r : Cde.Scalar} (p : OpenKernel scope ps r)
    (previous : Symbols Linked scope) (name : String) (defs : Definitions)
    (located : ∀ env, (program (moduleFrame env defs)).procedureAfter (ps := ps) (r := r) defs name =
      .ok (p.build (moduleFrame env defs) previous))
    (checked : CdeTop.Link.validate (CdeTop.Link.contains defs) name ps r
      (p.build (moduleFrame (fun _ => 0)) previous).describe = .ok ()) :
    ∃ sym, bindDefinition program defs name (p.build (moduleFrame (fun _ => 0)) previous) = .ok sym ∧
      sym.value = openFunction p previous ∧ sym.definition =
        ⟨name,ps,r,(p.build (moduleFrame (fun _ => 0)) previous).describe {}⟩ := by
  have project (env : Cde.Dim.Env) (bindings : Definitions) :
      (p.build (moduleFrame env bindings) previous).lower {} =
        p.build (kernelOperations env) (fun {_} i => (previous i).value) :=
    CdeTop.Link.lower_open (C := target env) (vars := variables env) (link := @resolve env bindings) p @previous {}
  suffices ∃ sym, bindDefinition program defs name (p.build (moduleFrame (fun _ => 0)) previous) = .ok sym ∧
      sym.value = openFunction p previous ∧ sym.definition.name = name by
    obtain ⟨sym,bound,value,_⟩ := this
    exact ⟨sym,bound,value,CdeTop.Link.definition_of_bind (C := target (fun _ => 0)) bound⟩
  apply CdeTop.Link.bind_of_validate (C := target (fun _ => 0)) (scope := defs) (name := name)
    (proc := p.build (moduleFrame (fun _ => 0)) previous) checked
  dsimp only [openFunction,procedureFunction]
  split
  · simp only [located, bind, Except.bind, pure, Except.pure, enter_suspend]
    apply congrArg (fun b : Cde.Dim.Env → Proc r ps => Except.ok (suspend ps fun () => withSizes ps #[] b))
    exact funext fun env => congrFun (project env defs) 0
  · split <;> simp only [located, bind, Except.bind, pure, Except.pure]
    all_goals
      apply congrArg (fun b : Proc r ps => Except.ok (suspend ps fun () => b))
      exact congrFun (project (fun _ => 0) defs) 0

/-- Observe a typed export of the ordinary module runner after its definition and replay passes. -/
theorem runModule_ref_of_visits {ps : List CdeTop.Param} {r : Cde.Scalar}
    (program : (C : CdeTop) → C.Module (CdeTop.Ref C ps r)) (defs : Definitions)
    {first : CdeTop.Ref (moduleFrame (fun _ => 0)) ps r}
    {last : CdeTop.Ref (moduleFrame (fun _ => 0) defs) ps r}
    (built : (program (moduleFrame (fun _ => 0))).linkWith (@bindDefinition _ program) = .ok (first,defs))
    (replay : (program (moduleFrame (fun _ => 0) defs)).linkWith
      (fun scope name _ => linkedAt defs scope.size name) = .ok (last,defs))
    (registered : (moduleFrame (fun _ => 0) defs).registered defs last.name last.symbol = true) :
    ((runModule (Exports := fun C => CdeTop.Ref C ps r) program).map (fun f => (f.name,f.symbol.value))) =
      .ok (last.name,last.symbol.value) := by
  have linked : linkDefinitions (Exports := fun C => CdeTop.Ref C ps r) program = .ok defs :=
    congrArg (Except.map Prod.snd) built
  have recover (actual : Definitions) (eq : actual = defs) :
      ∃ f : CdeTop.Ref (moduleFrame (fun _ => 0) actual) ps r,
        (program (moduleFrame (fun _ => 0) actual)).linkWith
          (fun scope name _ => linkedAt actual scope.size name) = .ok (f,actual) ∧
        (moduleFrame (fun _ => 0) actual).registered actual f.name f.symbol = true ∧
        (f.name,f.symbol.value) = (last.name,last.symbol.value) := by
    subst actual
    exact ⟨last,replay,registered,rfl⟩
  let actual := (linkDefinitions (Exports := fun C => CdeTop.Ref C ps r) program).toOption.getD #[]
  obtain ⟨f,returned,checked,same⟩ := recover actual (by simp [actual,linked,Except.toOption])
  have discard {α β : Type} {x : Except String α} {v : α} (ok : x = .ok v) (next : Except String β) :
      (x >>= fun _ => next) = next := by rw [ok]; rfl
  unfold runModule
  rw [discard linked]
  let select (x : CdeTop.Ref (moduleFrame (fun _ => 0) actual) ps r × Definitions) := do
    CdeTop.CheckExport.check (C := moduleFrame (fun _ => 0) actual) x.2 x.1
    pure x.1
  have selected : select (f,actual) = .ok f := by
    dsimp only [select,CdeTop.CheckExport.check]
    rw [ite_eq_left checked]
    rfl
  have pass := (congrArg (fun result => result >>= select) returned).trans selected
  exact (congrArg (Except.map fun v => (v.name,v.symbol.value)) pass).trans (congrArg Except.ok same)

section Writable

open CdeTop (Param ProcArgs BuiltWritable)
variable {ps : List Param} {r k : Cde.Scalar} {p : (C : CdeTop) → C.Proc ps r (some k)}

/-- Supply the ordinary inputs before passing the caller's writable buffer. -/
def applyWritable : (ps : List Param) → Proc r ps (some k) → ProcArgs ps →
    Array k.denote → Except Fault (r.denote × Array k.denote)
  | [], f, _ => f
  | q :: qs, f, xs =>
    let pair := ProcArgs.uncons q qs xs
    applyWritable qs (f pair.1) pair.2

private theorem writable_sizes (ps : List Param) (xs : ProcArgs ps)
    (ys : Array k.denote) (dims : Array Nat) (body : Cde.Dim.Env → Proc r ps (some k)) :
    applyWritable ps (withSizes ps dims body) xs ys =
    applyWritable ps (body fun i => ((ProcArgs.sizes ps xs dims).push ys.size)[i]?.getD 0) xs ys := by
  induction ps generalizing dims with
  | nil => rfl
  | cons q qs ih =>
    rw [applyWritable,applyWritable,ProcArgs.sizes,ProcArgs.foldl_cons]
    cases q with
    | base => exact ih _ dims (fun env => body env _)
    | array => exact ih _ (dims.push _) (fun env => body env _)

abbrev writableEnv (ps : List Param) (xs : ProcArgs ps) (n : Nat) : Cde.Dim.Env :=
  fun i => ((ProcArgs.sizes ps xs).push n)[i]?.getD 0

/-- A validated writable procedure opens the corresponding body on both
sides, with one dimension slot per input array and one for the output. -/
theorem runProc_writable (built : BuiltWritable p) {name : String}
    {B : CdeTop} {vars : CdeTop.Link.Variables B.toCde} {link : CdeTop.Link.Bind B}
    (valid : CdeTop.Link.validate (fun _ => false) name (ps ++ [.array k]) r
      (p (CdeTop.Link.top B vars @link)).describe = .ok ()) :
    ∃ f : Proc r ps (some k), runProc name p = .ok f ∧
      ∀ (xs : ProcArgs ps) (ys : Array k.denote),
      let env := writableEnv ps xs ys.size
      ∀ R : CdeTop.Operations.Relation (kernelOperations env) B,
      ∃ a : (kernelOperations env).Proc ps r (some k), CdeTop.Operations.Writes R ps a (p B) ∧
        applyWritable ps f xs ys = applyWritable ps (a 0) xs ys := by
  let body := fun env => (p (frame env)).lower {} 0
  refine ⟨withSizes ps #[] body, ?_, ?_⟩
  · have eq := CdeTop.Link.writable_same_description (A := target (fun _ => 0)) (B := B)
      built (variables _) vars (@resolve _ #[]) @link
    rw [← eq] at valid
    unfold runProc
    simp only [frame, valid, bind, Except.bind]
    rfl
  · intro xs ys env R
    refine ⟨p (target env),built _ _ R,?_⟩
    rw [writable_sizes]
    change applyWritable ps ((p (frame env)).lower {} 0) xs ys = _
    unfold frame
    rw [CdeTop.Link.lower_writable built]

end Writable

end LeanGen.Semantics
