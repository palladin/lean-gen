import LeanGen.LLVM.ProcedurePreservation
import LeanGen.Semantics.ModuleReplay

/-! Preservation for named exports of modules of tagless-final kernels. -/

set_option autoImplicit false
namespace LeanGen.LLVM.Preservation
open CdeTop (Declared Declarations Prototype Symbols References OpenKernel KernelModule)

private structure BindingAgreement (w : SizeWidth) (ir : Program) (p : Prototype)
    (source : Semantics.Linked p.params p.result) (native : LLVMCde.top.Symbol p.params p.result) : Prop where
  definition : source.definition = native.definition
  name : native.definition.name = p.name
  irName : (LLVMCde.linkedFunction native).decl.name = .mkSimple p.name
  correct : Callee w ir p.params p.result source.value (LLVMCde.linkedFunction native)

private abbrev ScopeAgreement (w : SizeWidth) (ir : Program) {scope : List Prototype}
    (source : Symbols Semantics.Linked scope) (native : Symbols LLVMCde.top.Symbol scope) :=
  ∀ {p : Prototype} (i : Declared scope p), BindingAgreement w ir p (source i) (native i)

private theorem contains_eq {scope : List Prototype} (source : Symbols Semantics.Linked scope)
    (native : Symbols LLVMCde.top.Symbol scope)
    (same : ∀ {p} (i : Declared scope p), (source i).definition = (native i).definition) :
    CdeTop.Link.contains (Symbols.entries scope source) = CdeTop.Link.contains (Symbols.entries scope native) := by
  funext key
  induction scope with
  | nil => simp [Symbols.entries,CdeTop.Link.contains_empty]
  | cons p tail ih =>
    have prior := ih (fun {_} i => source (.there i)) (fun {_} i => native (.there i)) (fun i => same (.there i))
    simpa only [CdeTop.Link.contains,Symbols.entries,Array.any_push,same (.here (p := p))] using
      congrArg (· || (p.name == key.name && (native .here).definition == key)) prior

private theorem function_name {name : String} {t : NativeType} {action : Build Lean.IR.VarId} {f : Function}
    (compiled : Build.function name t action = .ok f) : f.decl.name = .mkSimple name := by
  obtain ⟨⟨ret,s⟩,_,result⟩ := CdeTop.exists_of_bind_eq_ok compiled
  cases result
  rfl

private theorem found_binding {scope : List Prototype} {p : Prototype} {w : SizeWidth} {ir : Program}
    {source : Symbols Semantics.Linked scope} {native : Symbols LLVMCde.top.Symbol scope}
    (prior : ScopeAgreement w ir source native)
    (fresh : (Symbols.entries scope native).any (·.name == p.name) = false)
    (f : LLVMCde.top.Symbol p.params p.result) (named : (LLVMCde.linkedFunction f).decl.name = .mkSimple p.name)
    (suffix : Array (CdeTop.Entry LLVMCde.top.Symbol))
    (layout : ir = (((Symbols.entries scope native).push ⟨p.name,f⟩) ++ suffix).map
      (fun e => LLVMCde.linkedFunction e.symbol)) :
    ir.find? (·.decl.name == .mkSimple p.name) = some (LLVMCde.linkedFunction f) := by
  have absent : ((Symbols.entries scope native).map (fun e => LLVMCde.linkedFunction e.symbol)).find?
      (·.decl.name == .mkSimple p.name) = none := by
    apply Array.find?_eq_none.mpr
    intro fn mem eq
    obtain ⟨e,member,rfl⟩ := Array.mem_map.mp mem
    obtain ⟨q,i,rfl⟩ := Symbols.of_mem_entries native member
    rw [(prior i).irName] at eq
    have names : q.name = p.name := Lean.Name.str.inj (beq_iff_eq.mp eq) |>.2
    exact Array.any_eq_false'.mp fresh _ member (by simp [names])
  rw [layout,Array.map_append,Array.map_push,Array.find?_append,Array.find?_push,absent]
  simp [named]

private theorem open_callee {scope : List Prototype} {p : Prototype} {target : Target} {ir : Program}
    (body : OpenKernel scope p.params p.result) {source : Symbols Semantics.Linked scope}
    {native : Symbols LLVMCde.top.Symbol scope} (prior : ScopeAgreement target.width ir source native)
    {f : LLVMCde.top.Symbol p.params p.result}
    (bound : LLVMCde.top.bindProc (Symbols.entries scope native) p.name (body.build LLVMCde.top native) = .ok f)
    (found : ir.find? (·.decl.name == .mkSimple p.name) = some (LLVMCde.linkedFunction f))
    (accepted : (ir.check target).isOk = true) :
    Callee target.width ir p.params p.result (Semantics.openFunction body source) (LLVMCde.linkedFunction f) := by
  have compiled := LLVMCde.bound_open body @native bound
  have named := function_name compiled
  refine ⟨fun owner => ?_,?_,?_⟩
  · rw [named]; rfl
  · simpa only [named] using found
  intro mem xs
  let env : Cde.Dim.Env := fun i => (CdeTop.ProcArgs.sizes p.params xs.inputs)[i]?.getD 0
  let R : BodyRelation env := {
    exp := fun _ _ _ _ => False
    stm := fun _ _ _ _ => False
    proc := fun _ _ _ _ => False
    symbol := fun qs k a b => Callee target.width ir qs k a (LLVMCde.symbolFunction b) }
  have derived := body.construction (Semantics.kernelOperations env) LLVMCde.kernelOperations R
    (fun {_} i => (source i).value) (fun {_} i => (native i).value) (fun i => (prior i).correct)
  have exec := procedure_execution xs (fun i => by rw [xs.sizes_eq]) derived
    (fun h => h) (fun h => h) compiled (Array.mem_of_find?_eq_some found) accepted
  rw [xs.apply_eq,Semantics.applyBody_enter,Semantics.openFunction,Semantics.applyInputs_procedureFunction]
  rwa [xs.apply_eq] at exec

private theorem linked_export {scope exports : List Prototype} {p : Prototype} {α : Type}
    (m : Declarations scope exports) (entry : Declared exports p) (select : References LLVMCde.top exports → α)
    (program : Semantics.ExportBuilder p) {target : Target} {ir : Program}
    (accepted : (ir.check target).isOk = true)
    (srcRefs : Semantics.SourceRefs scope) (irRefs : References LLVMCde.top scope)
    (cur : Semantics.LinkCursor program m entry srcRefs)
    (refNames : ∀ {q} (i : Declared scope q), (srcRefs i).name = q.name)
    (prior : ScopeAgreement target.width ir (References.symbols srcRefs) (References.symbols irRefs))
    {out : α} {all : Array (CdeTop.Entry LLVMCde.top.Symbol)}
    (run : CdeTop.Module.linkWith.visit @LLVMCde.top.bindProc (m.build LLVMCde.top irRefs select)
      (Symbols.entries scope (References.symbols irRefs)) = .ok (out,all))
    (layout : ir = all.map (fun e => LLVMCde.linkedFunction e.symbol)) :
    ∃ src fn, ((Semantics.runModule (Exports := fun C => CdeTop.Ref C p.params p.result) program).map
      (fun ref => (ref.name,ref.symbol.value))) = .ok (p.name,src) ∧
      fn.decl.name = .mkSimple p.name ∧ Callee target.width ir p.params p.result src fn := by
  induction m with
  | done =>
    have e := prior entry
    exact ⟨_,_,cur.finish (refNames entry) ((congrArg CdeTop.Link.Definition.name e.definition).trans e.name),
      e.irName,e.correct⟩
  | define q body rest ih =>
    let source : Symbols Semantics.Linked _ := References.symbols srcRefs
    let native : Symbols LLVMCde.top.Symbol _ := References.symbols irRefs
    obtain ⟨fresh,nf,_,bound,tail⟩ := Declarations.visit_define_ok LLVMCde.top body rest @irRefs select
      @LLVMCde.top.bindProc run
    have named := function_name (LLVMCde.bound_open body @native bound)
    obtain ⟨suffix,append⟩ := CdeTop.Module.visit_extends _ @LLVMCde.top.bindProc tail
    rw [References.symbols_push,Symbols.entries_push] at append
    have found := found_binding prior fresh nf.symbol named suffix (layout.trans (congrArg _ append))
    obtain ⟨checked,key⟩ := LLVMCde.checked_binding bound
    have same : (body.build (Semantics.moduleFrame (fun _ => 0)) source).describe =
        (body.build LLVMCde.top native).describe :=
      funext (Semantics.describeOpen_eq body @source @native (fun i => (prior i).definition))
    have checkedSource : CdeTop.Link.validate (CdeTop.Link.contains (Symbols.entries _ source)) q.name q.params q.result
        (body.build (Semantics.moduleFrame (fun _ => 0)) source).describe = .ok () := by
      rw [same, contains_eq source native (fun i => (prior i).definition)]
      exact checked
    obtain ⟨sf,linked,value,srcKey⟩ := Semantics.bindDefinition_open program body @source q.name _ cur.here checkedSource
    have srcFresh := (Symbols.any_name_eq source native _).trans fresh
    obtain ⟨ref,refName,refValue,_⟩ := CdeTop.Module.ref_of_binding (Semantics.moduleFrame (fun _ => 0))
      q.name (body.build _ source) (@Semantics.bindDefinition _ program) _ srcFresh linked
    have next := cur.next srcFresh ref refName (by rwa [refValue])
    have agreement : BindingAgreement target.width ir q sf nf.symbol := {
      definition := by rw [srcKey,key,same]
      name := congrArg CdeTop.Link.Definition.name key
      irName := named
      correct := value ▸ open_callee body prior bound found accepted }
    apply ih entry select (Symbols.push (p := q) srcRefs ref) (Symbols.push (p := q) irRefs nf) next
    · intro v i
      cases i with
      | here => exact refName
      | there j => exact refNames j
    · intro v i
      cases i with
      | here => simpa only [References.symbols,Symbols.push,refValue] using agreement
      | there j => exact prior j
    · exact tail

/-- Every chosen declaration agrees with direct interpretation in the actual compiled module.
The native export record may package any references, independently of the entry being run. -/
theorem module_export_correct {exports : List Prototype} (m : KernelModule exports) {p : Prototype}
    (entry : Declared exports p) {α : Type} (select : References LLVMCde.top exports → α)
    [CdeTop.CheckExport LLVMCde.top α] (target : Target) (ir : Program) (xs : CdeTop.ProcArgs p.params)
    (compiled : LLVMCde.compileModule (m.toModule LLVMCde.top select) = .ok ir)
    (accepted : (ir.check target).isOk = true) (fits : (Invocation.ofInputs p.params xs {}).Fits target.width) :
    ∃ f, ((Semantics.runModule (Exports := fun C => CdeTop.Ref C p.params p.result) (m.exportProcedure entry)).map
      (fun ref => (ref.name,ref.symbol.value))) = .ok (p.name,f) ∧
      Agrees p.result (Semantics.applyInputs p.params f xs) (ir.lower target.width) (.mkSimple p.name)
        (Invocation.ofInputs p.params xs {}) target.width := by
  obtain ⟨_,_,run,layout⟩ := LLVMCde.entries_of_compileModule _ compiled
  obtain ⟨src,fn,linked,named,callee⟩ := linked_export m entry select (m.exportProcedure entry) accepted
    (Symbols.empty _) (Symbols.empty _) (Semantics.LinkCursor.start m entry) (fun i => nomatch i)
    (fun i => nomatch i) run layout
  obtain ⟨args,raw,values⟩ := actuals_of_inputs p.params xs {} fits
  have exec := callee.invoke _ args
  change args.raw #[] = _ at raw
  rw [raw,args.apply_eq,Semantics.applyBody_enter,values] at exec
  exact ⟨src,linked,(agrees_lower_iff ..).2 (exec.agrees (named ▸ callee.found))⟩

/-- Compiler correctness for every typed export of a module constructed from supported operations. -/
def ModuleCorrect {exports : List Prototype} (m : KernelModule exports) : Prop :=
  ∀ {p : Prototype} (entry : Declared exports p) (target : Target) (ir : Program) (xs : CdeTop.ProcArgs p.params),
    let input := Invocation.ofInputs p.params xs {}
    LLVMCde.compileModule (m.exportProcedure entry LLVMCde.top) = .ok ir →
    (ir.check target).isOk = true → input.Fits target.width →
    ∃ f, ((Semantics.runModule (Exports := fun C => CdeTop.Ref C p.params p.result) (m.exportProcedure entry)).map
      (fun ref => (ref.name,ref.symbol.value))) = .ok (p.name,f) ∧
      Agrees p.result (Semantics.applyInputs p.params f xs) (ir.lower target.width) (.mkSimple p.name) input target.width

theorem module_correct {exports : List Prototype} (m : KernelModule exports) : ModuleCorrect m := by
  intro p entry target ir xs input compiled accepted fits
  exact module_export_correct m entry (fun refs => refs entry) target ir xs compiled accepted fits

/-- A source specification for a selected export transfers to the IR of the whole module. -/
theorem module_export_agrees {exports : List Prototype} (m : KernelModule exports) {p : Prototype}
    (entry : Declared exports p) {α : Type} (select : References LLVMCde.top exports → α)
    [CdeTop.CheckExport LLVMCde.top α] {target : Target} {ir : Program} (xs : CdeTop.ProcArgs p.params)
    {result : Except Semantics.Fault p.result.denote}
    (compiled : LLVMCde.compileModule (m.toModule LLVMCde.top select) = .ok ir)
    (accepted : (ir.check target).isOk = true) (fits : (Invocation.ofInputs p.params xs {}).Fits target.width)
    (source : ((Semantics.runModule (Exports := fun C => CdeTop.Ref C p.params p.result) (m.exportProcedure entry)).map
      (fun ref => Semantics.applyInputs p.params ref.symbol.value xs)) = .ok result) :
    Agrees p.result result (ir.lower target.width) (.mkSimple p.name) (Invocation.ofInputs p.params xs {}) target.width := by
  obtain ⟨f,linked,agrees⟩ := module_export_correct m entry select target ir xs compiled accepted fits
  generalize run : Semantics.runModule (Exports := fun C => CdeTop.Ref C p.params p.result)
    (m.exportProcedure entry) = out at source linked
  cases out with
  | error msg => contradiction
  | ok ref =>
    have same := congrArg Prod.snd (Except.ok.inj linked)
    change ref.symbol.value = f at same
    rw [← same] at agrees
    exact (Except.ok.inj source) ▸ agrees

end LeanGen.LLVM.Preservation
