import LeanGenX64.Preservation.Exports
import LeanGen.Semantics.ModuleReplay

/-! Each declaration may call the procedures that precede it. Follow the
same typed references through both linkers, including calls eliminated
by the unary selector. -/

set_option autoImplicit false
namespace LeanGen.X64Cde
open X64 (generator Build Module leaf?)

theorem entries_of_compileModule {α : Type} (m : top.Module α) [CdeTop.CheckExport top α]
    {fs : Module} (compiled : X64Cde.compileModule m = .ok fs) :
    ∃ value entries, m.linkWith @top.bindProc = .ok (value,entries) ∧
      fs = entries.map (fun e => e.symbol.value.function) := by
  obtain ⟨⟨value,entries⟩,linked,out⟩ := CdeTop.exists_of_bind_eq_ok compiled
  unfold CdeTop.Module.link at linked
  obtain ⟨⟨v,all⟩,built,result⟩ := CdeTop.exists_of_bind_eq_ok linked
  obtain ⟨_,_,eq⟩ := CdeTop.exists_of_bind_eq_ok result
  cases eq
  refine ⟨_, _, built, ?_⟩
  let code := entries.map (fun e => e.symbol.value.function)
  change Module.verify id code = .ok fs at out
  unfold Module.verify at out
  cases h : Module.check (id code) with
  | error msg => rw [h] at out; contradiction
  | ok u => rw [h] at out; exact (Except.ok.inj out).symm

theorem bound_open {scope : List CdeTop.Prototype} {ps : List CdeTop.Param} {r : Cde.Scalar}
    (p : CdeTop.OpenKernel scope ps r) (previous : CdeTop.Symbols top.Symbol scope)
    {name : String} {sym : top.Symbol ps r}
    (bound : top.bindProc (CdeTop.Symbols.entries scope previous) name (p.build top previous) = .ok sym) :
    let describe := (p.build top previous).describe
    CdeTop.Link.validate (CdeTop.Link.contains (CdeTop.Symbols.entries scope previous))
      name ps r describe = .ok () ∧
    sym.definition = ⟨name,ps,r,describe {}⟩ ∧
    (callee sym.value).name = name ∧
    (X64.leaf? ⟨name,ps,r,describe {}⟩ = some (callee sym.value) ∨
      Build.function name (.scalar r)
        (procedureAction (p.build kernelOperations (fun {_} i => (previous i).value))) =
          .ok (callee sym.value)) := by
  let defs := CdeTop.Symbols.entries scope previous
  let proc := p.build top previous
  refine ⟨CdeTop.Link.validate_of_bind (C := generator.target) (interpret := @Native.Generator.interpret generator) bound,
    CdeTop.Link.definition_of_bind (C := generator.target) (interpret := @Native.Generator.interpret generator) bound, ?_⟩
  have impl := CdeTop.Link.bind_value_of_ok (C := generator.target) (interpret := @Native.Generator.interpret generator)
    (scope := defs) (name := name) (proc := proc) (symbol := sym) bound
  unfold Native.Generator.interpret at impl
  cases h : X64.leaf? ⟨name,ps,r,proc.describe {}⟩ with
  | some f =>
    rw [show generator.leaf? = leaf? from rfl, h] at impl
    have eq : f = callee sym.value := congrArg Native.Generator.Symbol.function (Except.ok.inj impl)
    refine ⟨?_, .inl (congrArg some eq)⟩
    rw [← eq]
    have chosen := (Option.filter_eq_some_iff.mp h).1
    unfold X64.Leaf.candidate? at chosen
    split at chosen
    · rename_i name' e same
      obtain ⟨rfl,_,_,_⟩ := CdeTop.Link.Definition.mk.inj same
      obtain ⟨code,_,result⟩ := Option.bind_eq_some_iff.mp chosen
      obtain rfl := Option.some.inj result
      rfl
    · contradiction
  | none =>
    rw [show generator.leaf? = leaf? from rfl, h] at impl
    have project := CdeTop.Link.lower_open (C := generator.target) (vars := generator.variables)
      (link := @Native.Generator.interpret generator) p @previous {}
    change generator.bindFunction name (proc.lower {}) = .ok sym.value at impl
    unfold proc at impl
    rw [project] at impl
    obtain ⟨f,built,same⟩ := CdeTop.exists_of_bind_eq_ok impl
    have eq : f = callee sym.value := congrArg Native.Generator.Symbol.function (Except.ok.inj same)
    refine ⟨?_,.inr (built.trans (congrArg Except.ok eq))⟩
    rw [show generator.function = Build.function from rfl] at built
    unfold Build.function at built
    obtain ⟨⟨_,_⟩,_,result⟩ := CdeTop.exists_of_bind_eq_ok built
    rw [← eq]
    cases result
    rfl

end LeanGen.X64Cde

namespace LeanGen.X64
open CdeTop (Declared Declarations Prototype Symbols References OpenKernel KernelModule)
open X64Cde (callee)
namespace Preservation

private structure BindingAgreement (fs : Module) (need : Nat) (p : Prototype)
    (source : Semantics.Linked p.params p.result) (native : X64Cde.top.Symbol p.params p.result) : Prop where
  definition : source.definition = native.definition
  name : native.definition.name = p.name
  params : native.definition.params = p.params
  result : native.definition.result = p.result
  named : (callee native.value).name = p.name
  exported : fs.any (·.name == p.name) = true
  inlineBody : Native.Leaf.Inline source.value native.definition.body
  correct : Implements fs need p.name p.params p.result source.value

private abbrev ScopeAgreement (fs : Module) (need : Nat) {scope : List Prototype}
    (source : Symbols Semantics.Linked scope) (native : Symbols X64Cde.top.Symbol scope) :=
  ∀ {p : Prototype} (i : Declared scope p), BindingAgreement fs need p (source i) (native i)

private theorem contains_eq {scope : List Prototype} (source : Symbols Semantics.Linked scope)
    (native : Symbols X64Cde.top.Symbol scope)
    (same : ∀ {p} (i : Declared scope p), (source i).definition = (native i).definition) :
    CdeTop.Link.contains (Symbols.entries scope source) = CdeTop.Link.contains (Symbols.entries scope native) := by
  funext key
  induction scope with
  | nil => simp [Symbols.entries,CdeTop.Link.contains_empty]
  | cons p tail ih =>
    have prior := ih (fun {_} i => source (.there i)) (fun {_} i => native (.there i)) (fun i => same (.there i))
    simpa only [CdeTop.Link.contains,Symbols.entries,Array.any_push,same (.here (p := p))] using
      congrArg (· || (p.name == key.name && (native .here).definition == key)) prior

private theorem located_of_mem {fs : Module} {f : Function} (h : f ∈ fs) : Located fs f := by
  obtain ⟨l,r,eq⟩ := List.append_of_mem (show f ∈ fs.toList by simpa)
  exact ⟨l.flatMap (·.code),r.flatMap (·.code),by simp [Native.Module.directives,eq,List.append_assoc]⟩

private theorem open_implements {scope : List Prototype} {q : Prototype} {fs : Module} {need : Nat}
    (body : OpenKernel scope q.params q.result) {source : Symbols Semantics.Linked scope}
    {native : Symbols X64Cde.top.Symbol scope} (prior : ScopeAgreement fs need source native)
    {f : Function} (loc : Located fs f)
    (selected : leaf? ⟨q.name,q.params,q.result,(body.build X64Cde.top native).describe {}⟩ = some f ∨
      Build.function q.name (.scalar q.result)
        (X64Cde.procedureAction (body.build X64Cde.kernelOperations (fun {_} i => (native i).value))) =
          .ok f)
    (inlined : Native.Leaf.Inline (Semantics.openFunction body source) ((body.build X64Cde.top native).describe {})) :
    ∃ cost, cost ≤ 32832 ∧ cost % 16 = 0 ∧
      Implements fs (need+cost) q.name q.params q.result (Semantics.openFunction body source) := by
  rcases selected with fast | regular
  · exact ⟨0,by decide,rfl,selected_implements inlined fast loc⟩
  refine regular_implements regular ?_ loc
  intro xs ret mid built
  let env := dimensions q.params xs
  have paired := body.construction (Semantics.kernelOperations env) X64Cde.kernelOperations
    (imports env fs need) (fun {_} i => (source i).value) (fun {_} i => (native i).value)
    (fun i => by
      change Implements fs need (callee (native i).value).name _ _ _
      rw [(prior i).named]
      exact (prior i).correct)
  unfold Semantics.openFunction
  rw [Semantics.applyInputs_procedureFunction]
  exact procedure_entry paired xs #[] rfl (fun _ => rfl) built

private theorem linked_export {scope exports : List Prototype} {p : Prototype} {α : Type}
    (m : Declarations scope exports) (entry : Declared exports p) (select : References X64Cde.top exports → α)
    (program : Semantics.ExportBuilder p) {fs : Module}
    (srcRefs : Semantics.SourceRefs scope) (refs : References X64Cde.top scope)
    (cur : Semantics.LinkCursor program m entry srcRefs)
    (refNames : ∀ {q} (i : Declared scope q), (srcRefs i).name = q.name)
    (need : Nat) (bounded : need ≤ scope.length * 32832) (aligned : need % 16 = 0)
    (prior : ScopeAgreement fs need (References.symbols srcRefs) (References.symbols refs))
    {out : α} {all : Array (CdeTop.Entry X64Cde.top.Symbol)}
    (run : CdeTop.Module.linkWith.visit @X64Cde.top.bindProc (m.build X64Cde.top refs select)
      (Symbols.entries scope (References.symbols refs)) = .ok (out,all))
    (layout : fs = all.map (fun e => callee e.symbol.value)) :
    fs.any (·.name == p.name) = true ∧
    ∃ fn, ((Semantics.runModule (Exports := fun C => CdeTop.Ref C p.params p.result) program).map
      (fun ref => (ref.name,ref.symbol.value))) = .ok (p.name,fn) ∧
      ∃ bytes, bytes ≤ exports.length * 32832 ∧ bytes % 16 = 0 ∧
        Implements fs bytes p.name p.params p.result fn := by
  induction m generalizing need with
  | done =>
    have e := prior entry
    exact ⟨e.exported, _, cur.finish (refNames entry) ((congrArg CdeTop.Link.Definition.name e.definition).trans e.name),
      need,bounded,aligned,e.correct⟩
  | define q body rest ih =>
    let source : Symbols Semantics.Linked _ := References.symbols srcRefs
    let native : Symbols X64Cde.top.Symbol _ := References.symbols refs
    obtain ⟨fresh,nf,_,bound,tail⟩ := Declarations.visit_define_ok X64Cde.top body rest @refs select
      @X64Cde.top.bindProc run
    obtain ⟨checked,key,named,selected⟩ := X64Cde.bound_open body @native bound
    have mem : ⟨q.name,nf.symbol⟩ ∈ all := by
      obtain ⟨suffix,append⟩ := CdeTop.Module.visit_extends _ @X64Cde.top.bindProc tail
      rw [References.symbols_push,Symbols.entries_push] at append
      rw [append]
      exact Array.mem_append.mpr (.inl (Array.mem_push.mpr (.inr rfl)))
    have member : callee nf.symbol.value ∈ fs := by
      rw [layout]
      exact Array.mem_map.mpr ⟨_,mem,rfl⟩
    have loc := located_of_mem member
    have same : (body.build (Semantics.moduleFrame (fun _ => 0)) source).describe =
        (body.build X64Cde.top native).describe :=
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
    have inlined := Native.Leaf.inline_open generator body @source @native
      (fun i => ⟨(prior i).params,(prior i).result,(prior i).inlineBody⟩)
    obtain ⟨cost,maxCost,align,impl⟩ := open_implements (q := q) body prior loc selected inlined
    have agreement : BindingAgreement fs (need+cost) q sf nf.symbol := {
      definition := by rw [srcKey,key,same]
      name := congrArg CdeTop.Link.Definition.name key
      params := congrArg CdeTop.Link.Definition.params key
      result := congrArg CdeTop.Link.Definition.result key
      named := named
      exported := Array.any_eq_true'.mpr ⟨_, member, beq_iff_eq.mpr named⟩
      inlineBody := by rw [value,key]; exact inlined
      correct := by rw [value]; exact impl }
    apply ih entry select (Symbols.push (p := q) srcRefs ref) (Symbols.push (p := q) refs nf)
      next _ (need+cost) _ _ _ tail
    · intro v i
      cases i with
      | here => exact refName
      | there j => exact refNames j
    · rw [List.length_cons,Nat.succ_mul]
      omega
    · omega
    · intro v i
      cases i with
      | here => simpa only [References.symbols,Symbols.push,refValue] using agreement
      | there j => exact { (prior j) with correct := (prior j).correct.grow (Nat.le_add_right ..) }

end Preservation

private theorem compileModule_result {exports : List Prototype} (m : KernelModule exports) {p : Prototype}
    (entry : Declared exports p) {α : Type} (select : References X64Cde.top exports → α)
    [CdeTop.CheckExport X64Cde.top α] {fs : Module}
    (compiled : X64Cde.compileModule (m.toModule X64Cde.top select) = .ok fs) :
    fs.any (·.name == p.name) = true ∧
    ∃ fn, ((Semantics.runModule (Exports := fun C => CdeTop.Ref C p.params p.result)
        (m.exportProcedure entry)).map (fun ref => (ref.name, ref.symbol.value))) = .ok (p.name,fn) ∧
      ∃ bytes, bytes ≤ exports.length * 32832 ∧ bytes % 16 = 0 ∧
        Preservation.ModuleAgrees (lower (Module.plan fs)) bytes p.name p.params p.result (Semantics.applyInputs p.params fn) := by
  obtain ⟨_,_,run,layout⟩ := X64Cde.entries_of_compileModule _ compiled
  exact Preservation.linked_export m entry select (m.exportProcedure entry)
    (Symbols.empty _) (Symbols.empty _) (Semantics.LinkCursor.start m entry)
    (fun i => nomatch i) 0 (Nat.zero_le _) rfl (fun i => nomatch i) run layout

/-- Each typed procedure of a successfully compiled module agrees with the
directly linked semantic function for every valid invocation. A safe stack
allowance is bounded by the number of declarations times the maximum frame. -/
theorem compileModule_correct {exports : List Prototype} (m : KernelModule exports) {p : Prototype}
    (entry : Declared exports p) {α : Type} (select : References X64Cde.top exports → α)
    [CdeTop.CheckExport X64Cde.top α] {program : Program}
    (compiled : X64Cde.compileProgram (m.toModule X64Cde.top select) = .ok program) :
    ∃ fn, ((Semantics.runModule (Exports := fun C => CdeTop.Ref C p.params p.result)
        (m.exportProcedure entry)).map (fun ref => (ref.name, ref.symbol.value))) = .ok (p.name,fn) ∧
      ∃ bytes, bytes ≤ exports.length * 32832 ∧ bytes % 16 = 0 ∧
        Preservation.ModuleAgrees program bytes p.name p.params p.result (Semantics.applyInputs p.params fn) :=
  by
    obtain ⟨fs,build,out⟩ := CdeTop.exists_of_bind_eq_ok compiled
    rw [(prepare_ok.mp out).1]
    exact (compileModule_result m entry select build).2

/-- Transfer a specification for one named procedure through compilation
of the entire module, independently of how the exports are packaged. -/
theorem compileModule_spec {exports : List Prototype} (m : KernelModule exports) {p : Prototype}
    (entry : Declared exports p) {α : Type} (select : References X64Cde.top exports → α)
    [CdeTop.CheckExport X64Cde.top α] {program : Program}
    (spec : CdeTop.ProcArgs p.params → p.result.denote)
    (compiled : X64Cde.compileProgram (m.toModule X64Cde.top select) = .ok program)
    (correct : ∀ xs, ((Semantics.runModule (Exports := fun C => CdeTop.Ref C p.params p.result)
      (m.exportProcedure entry)).map (fun ref => Semantics.applyInputs p.params ref.symbol.value xs)) =
        .ok (.ok (spec xs))) :
    ∃ bytes, bytes ≤ exports.length * 32832 ∧ bytes % 16 = 0 ∧
      Preservation.ModuleAgrees program bytes p.name p.params p.result (fun xs => .ok (spec xs)) := by
  obtain ⟨fn,linked,proof⟩ := compileModule_correct m entry select compiled
  have eq : Semantics.applyInputs p.params fn = (fun xs => .ok (spec xs)) := by
    funext xs
    specialize correct xs
    cases h : Semantics.runModule (Exports := fun C => CdeTop.Ref C p.params p.result)
        (m.exportProcedure entry) with
    | error msg => rw [h] at linked; contradiction
    | ok ref =>
      rw [h] at linked correct
      obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj linked)
      exact Except.ok.inj correct
  rw [← eq]
  exact proof

end LeanGen.X64
