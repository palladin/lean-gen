import LeanGen.Kraken.Preservation.Exports
import LeanGen.Semantics.ModuleReplay

/-! Each declaration may call the procedures that precede it. Follow the
same typed references through both linkers, including calls eliminated
by the unary selector. -/

set_option autoImplicit false
namespace LeanGen.AArch64
open CdeTop (Declared Declarations Prototype Symbols References OpenKernel KernelModule)
open AArch64Cde (callee)
namespace Preservation

private structure BindingAgreement (fs : Module) (need : Nat) (p : Prototype)
    (source : Semantics.Linked p.params p.result) (native : AArch64Cde.top.Symbol p.params p.result) : Prop where
  definition : source.definition = native.definition
  name : native.definition.name = p.name
  params : native.definition.params = p.params
  result : native.definition.result = p.result
  named : (callee native.value).name = p.name
  exported : fs.any (·.name == p.name) = true
  inlineBody : Native.Leaf.Inline source.value native.definition.body
  correct : Implements fs need p.name p.params p.result source.value

private abbrev ScopeAgreement (fs : Module) (need : Nat) {scope : List Prototype}
    (source : Symbols Semantics.Linked scope) (native : Symbols AArch64Cde.top.Symbol scope) :=
  ∀ {p : Prototype} (i : Declared scope p), BindingAgreement fs need p (source i) (native i)

private theorem contains_eq {scope : List Prototype} (source : Symbols Semantics.Linked scope)
    (native : Symbols AArch64Cde.top.Symbol scope)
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
  exact ⟨l.flatMap (·.code),r.flatMap (·.code),by simp [Module.program,eq,List.append_assoc]⟩

private theorem open_implements {scope : List Prototype} {q : Prototype} {fs : Module} {need : Nat}
    (body : OpenKernel scope q.params q.result) {source : Symbols Semantics.Linked scope}
    {native : Symbols AArch64Cde.top.Symbol scope} (prior : ScopeAgreement fs need source native)
    {f : Function} (loc : Located fs f)
    (selected : leaf? ⟨q.name,q.params,q.result,(body.build AArch64Cde.top native).describe {}⟩ = some f ∨
      Build.function q.name (.scalar q.result)
        (AArch64Cde.procedureAction (body.build AArch64Cde.kernelOperations (fun {_} i => (native i).value))) =
          .ok f)
    (inlined : Native.Leaf.Inline (Semantics.openFunction body source) ((body.build AArch64Cde.top native).describe {})) :
    ∃ cost, cost ≤ 32784 ∧ cost % 16 = 0 ∧
      Implements fs (need+cost) q.name q.params q.result (Semantics.openFunction body source) := by
  rcases selected with fast | regular
  · exact ⟨0,by decide,rfl,selected_implements inlined fast loc⟩
  refine regular_implements regular ?_ loc
  intro xs ret mid built
  let env := dimensions q.params xs
  have paired := body.construction (Semantics.kernelOperations env) AArch64Cde.kernelOperations
    (imports env fs need) (fun {_} i => (source i).value) (fun {_} i => (native i).value)
    (fun i => by
      change Implements fs need (callee (native i).value).name _ _ _
      rw [(prior i).named]
      exact (prior i).correct)
  unfold Semantics.openFunction
  rw [Semantics.applyInputs_procedureFunction]
  exact procedure_entry paired xs #[] rfl (fun _ => rfl) built

private theorem linked_export {scope exports : List Prototype} {p : Prototype} {α : Type}
    (m : Declarations scope exports) (entry : Declared exports p) (select : References AArch64Cde.top exports → α)
    (program : Semantics.ExportBuilder p) {fs : Module}
    (srcRefs : Semantics.SourceRefs scope) (refs : References AArch64Cde.top scope)
    (cur : Semantics.LinkCursor program m entry srcRefs)
    (refNames : ∀ {q} (i : Declared scope q), (srcRefs i).name = q.name)
    (need : Nat) (bounded : need ≤ scope.length * 32784) (aligned : need % 16 = 0)
    (prior : ScopeAgreement fs need (References.symbols srcRefs) (References.symbols refs))
    {out : α} {all : Array (CdeTop.Entry AArch64Cde.top.Symbol)}
    (run : CdeTop.Module.linkWith.visit @AArch64Cde.top.bindProc (m.build AArch64Cde.top refs select)
      (Symbols.entries scope (References.symbols refs)) = .ok (out,all))
    (layout : fs = all.map (fun e => callee e.symbol.value)) :
    fs.any (·.name == p.name) = true ∧
    ∃ fn, ((Semantics.runModule (Exports := fun C => CdeTop.Ref C p.params p.result) program).map
      (fun ref => (ref.name,ref.symbol.value))) = .ok (p.name,fn) ∧
      ∃ bytes, bytes ≤ exports.length * 32784 ∧ bytes % 16 = 0 ∧
        Implements fs bytes p.name p.params p.result fn := by
  induction m generalizing need with
  | done =>
    have e := prior entry
    exact ⟨e.exported, _, cur.finish (refNames entry) ((congrArg CdeTop.Link.Definition.name e.definition).trans e.name),
      need,bounded,aligned,e.correct⟩
  | define q body rest ih =>
    let source : Symbols Semantics.Linked _ := References.symbols srcRefs
    let native : Symbols AArch64Cde.top.Symbol _ := References.symbols refs
    obtain ⟨fresh,nf,_,bound,tail⟩ := Declarations.visit_define_ok AArch64Cde.top body rest @refs select
      @AArch64Cde.top.bindProc run
    obtain ⟨checked,key,named,selected⟩ := AArch64Cde.bound_open body @native bound
    have mem : ⟨q.name,nf.symbol⟩ ∈ all := by
      obtain ⟨suffix,append⟩ := CdeTop.Module.visit_extends _ @AArch64Cde.top.bindProc tail
      rw [References.symbols_push,Symbols.entries_push] at append
      rw [append]
      exact Array.mem_append.mpr (.inl (Array.mem_push.mpr (.inr rfl)))
    have member : callee nf.symbol.value ∈ fs := by
      rw [layout]
      exact Array.mem_map.mpr ⟨_,mem,rfl⟩
    have loc := located_of_mem member
    have same : (body.build (Semantics.moduleFrame (fun _ => 0)) source).describe =
        (body.build AArch64Cde.top native).describe :=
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
    (entry : Declared exports p) {α : Type} (select : References AArch64Cde.top exports → α)
    [CdeTop.CheckExport AArch64Cde.top α] {fs : Module}
    (compiled : AArch64Cde.compileModule (m.toModule AArch64Cde.top select) = .ok fs) :
    fs.any (·.name == p.name) = true ∧
    ∃ fn, ((Semantics.runModule (Exports := fun C => CdeTop.Ref C p.params p.result)
        (m.exportProcedure entry)).map (fun ref => (ref.name, ref.symbol.value))) = .ok (p.name,fn) ∧
      ∃ bytes, bytes ≤ exports.length * 32784 ∧ bytes % 16 = 0 ∧
        Preservation.ModuleAgrees fs bytes p.name p.params p.result (Semantics.applyInputs p.params fn) := by
  obtain ⟨_,_,run,layout⟩ := AArch64Cde.entries_of_compileModule _ compiled
  exact Preservation.linked_export m entry select (m.exportProcedure entry)
    (Symbols.empty _) (Symbols.empty _) (Semantics.LinkCursor.start m entry)
    (fun i => nomatch i) 0 (Nat.zero_le _) rfl (fun i => nomatch i) run layout

/-- A declared procedure is present in the runner's entry table. -/
theorem compileModule_exported {exports : List Prototype} (m : KernelModule exports) {p : Prototype}
    (entry : Declared exports p) {α : Type} (select : References AArch64Cde.top exports → α)
    [CdeTop.CheckExport AArch64Cde.top α] {fs : Module}
    (compiled : AArch64Cde.compileModule (m.toModule AArch64Cde.top select) = .ok fs) :
    fs.any (·.name == p.name) = true :=
  (compileModule_result m entry select compiled).1

/-- Each typed procedure of a successfully compiled module agrees with the
directly linked semantic function for every valid invocation. A safe stack
allowance is bounded by the number of declarations times the maximum frame. -/
theorem compileModule_correct {exports : List Prototype} (m : KernelModule exports) {p : Prototype}
    (entry : Declared exports p) {α : Type} (select : References AArch64Cde.top exports → α)
    [CdeTop.CheckExport AArch64Cde.top α] {fs : Module}
    (compiled : AArch64Cde.compileModule (m.toModule AArch64Cde.top select) = .ok fs) :
    ∃ fn, ((Semantics.runModule (Exports := fun C => CdeTop.Ref C p.params p.result)
        (m.exportProcedure entry)).map (fun ref => (ref.name, ref.symbol.value))) = .ok (p.name,fn) ∧
      ∃ bytes, bytes ≤ exports.length * 32784 ∧ bytes % 16 = 0 ∧
        Preservation.ModuleAgrees fs bytes p.name p.params p.result (Semantics.applyInputs p.params fn) :=
  (compileModule_result m entry select compiled).2

/-- Transfer a specification for one named procedure through compilation
of the entire module, independently of how the exports are packaged. -/
theorem compileModule_spec {exports : List Prototype} (m : KernelModule exports) {p : Prototype}
    (entry : Declared exports p) {α : Type} (select : References AArch64Cde.top exports → α)
    [CdeTop.CheckExport AArch64Cde.top α] {fs : Module}
    (spec : CdeTop.ProcArgs p.params → p.result.denote)
    (compiled : AArch64Cde.compileModule (m.toModule AArch64Cde.top select) = .ok fs)
    (correct : ∀ xs, ((Semantics.runModule (Exports := fun C => CdeTop.Ref C p.params p.result)
      (m.exportProcedure entry)).map (fun ref => Semantics.applyInputs p.params ref.symbol.value xs)) =
        .ok (.ok (spec xs))) :
    ∃ bytes, bytes ≤ exports.length * 32784 ∧ bytes % 16 = 0 ∧
      Preservation.ModuleAgrees fs bytes p.name p.params p.result (fun xs => .ok (spec xs)) := by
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

end LeanGen.AArch64
