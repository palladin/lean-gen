import LeanGenX64.LeafCorrectness
import LeanGen.Semantics.ModuleReplay

/-! Follow a declared export through both linkers. Earlier definitions supply
the semantic environment for nested calls, including any the selector inlines. -/

set_option autoImplicit false

namespace LeanGen.X64.Leaf
open CdeTop (Declared Declarations Prototype Symbols References OpenKernel KernelModule)
open X64Cde (top)

private structure Binding (fs : Module) (p : Prototype)
    (source : Semantics.Linked p.params p.result) (native : top.Symbol p.params p.result) : Prop where
  definition : source.definition = native.definition
  name : native.definition.name = p.name
  params : native.definition.params = p.params
  result : native.definition.result = p.result
  inlineBody : Native.Leaf.Inline source.value native.definition.body
  emitted : ∀ {f}, leaf? native.definition = some f → f ∈ fs

private abbrev Scope (fs : Module) {scope : List Prototype}
    (source : Symbols Semantics.Linked scope) (native : Symbols top.Symbol scope) :=
  ∀ {p : Prototype} (i : Declared scope p), Binding fs p (source i) (native i)

private theorem contains_eq {scope : List Prototype} (source : Symbols Semantics.Linked scope)
    (native : Symbols top.Symbol scope)
    (same : ∀ {p} (i : Declared scope p), (source i).definition = (native i).definition) :
    CdeTop.Link.contains (Symbols.entries scope source) = CdeTop.Link.contains (Symbols.entries scope native) := by
  funext key
  induction scope with
  | nil => simp [Symbols.entries,CdeTop.Link.contains_empty]
  | cons p tail ih =>
    have prior := ih (fun {_} i => source (.there i)) (fun {_} i => native (.there i)) (fun i => same (.there i))
    simpa only [CdeTop.Link.contains,Symbols.entries,Array.any_push,same (.here (p := p))] using
      congrArg (· || (p.name == key.name && (native .here).definition == key)) prior

private theorem entries_of_compile {α : Type} (m : top.Module α) [CdeTop.CheckExport top α]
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

/-- Selection can be checked on the source definitions before native execution. -/
def SelectedExport {p : Prototype} (program : Semantics.ExportBuilder p) : Prop :=
  let defs := Semantics.linkDefinitions (Exports := fun C => CdeTop.Ref C p.params p.result) program
  (defs.toOption.any fun ds => ds.all (fun e => e.name != p.name || (leaf? e.symbol.definition).isSome)) = true

private def Linked (fs : Module) {p : Prototype} (program : Semantics.ExportBuilder p) : Prop :=
  ∃ fn, ((Semantics.runModule (Exports := fun C => CdeTop.Ref C p.params p.result) program).map
      (fun ref => (ref.name, ref.symbol.value))) = .ok (p.name,fn) ∧
    ∃ term, Native.Leaf.Inline fn term ∧
      (SelectedExport (p := p) program → ∃ f ∈ fs, leaf? ⟨p.name,p.params,p.result,term⟩ = some f)

private theorem linked_export {scope exports : List Prototype} {p : Prototype} {α : Type}
    (m : Declarations scope exports) (entry : Declared exports p) (select : References top exports → α)
    (program : Semantics.ExportBuilder p) {fs : Module}
    (srcRefs : Semantics.SourceRefs scope) (refs : References top scope)
    (cur : Semantics.LinkCursor program m entry srcRefs)
    (refNames : ∀ {q} (i : Declared scope q), (srcRefs i).name = q.name)
    (prior : Scope fs (References.symbols srcRefs) (References.symbols refs))
    {out : α} {all : Array (CdeTop.Entry top.Symbol)}
    (run : CdeTop.Module.linkWith.visit @top.bindProc (m.build top refs select)
      (Symbols.entries scope (References.symbols refs)) = .ok (out,all))
    (layout : fs = all.map (fun e => e.symbol.value.function)) :
    Linked (p := p) fs program := by
  induction m with
  | done =>
    have e := prior entry
    refine ⟨_,cur.finish (refNames entry) ((congrArg CdeTop.Link.Definition.name e.definition).trans e.name),
      _,e.inlineBody,?_⟩
    intro selected
    have link := cur.first
    have defs : Semantics.linkDefinitions (Exports := fun C => CdeTop.Ref C p.params p.result) program =
        .ok (Symbols.entries _ (References.symbols srcRefs)) := by
      unfold Semantics.linkDefinitions
      rw [link]
      rfl
    unfold SelectedExport at selected
    rw [defs] at selected
    have chosen := Array.all_eq_true'.mp (show (Symbols.entries _ (References.symbols srcRefs)).all
      (fun e => e.name != p.name || (leaf? e.symbol.definition).isSome) = true from selected)
    have fast := chosen _ (Symbols.mem_entries (References.symbols srcRefs) entry)
    simp only [bne_self_eq_false, Bool.false_or, e.definition] at fast
    obtain ⟨f, hit⟩ := Option.isSome_iff_exists.mp fast
    refine ⟨f, e.emitted hit, ?_⟩
    have repack (d : CdeTop.Link.Definition) (hn : d.name = p.name)
        (hp : d.params = p.params) (hr : d.result = p.result) :
        CdeTop.Link.Definition.mk p.name p.params p.result d.body = d := by
      rw [← hn, ← hp, ← hr]
    rw [repack _ e.name e.params e.result]
    exact hit
  | define q body rest ih =>
    let source : Symbols Semantics.Linked _ := References.symbols srcRefs
    let native : Symbols top.Symbol _ := References.symbols refs
    obtain ⟨fresh,nf,_,bound,tail⟩ := Declarations.visit_define_ok top body rest @refs select
      @top.bindProc run
    have checked := CdeTop.Link.validate_of_bind (C := generator.target)
      (interpret := @Native.Generator.interpret generator) bound
    have key := CdeTop.Link.definition_of_bind (C := generator.target)
      (interpret := @Native.Generator.interpret generator) bound
    have mem : ⟨q.name,nf.symbol⟩ ∈ all := by
      obtain ⟨suffix,append⟩ := CdeTop.Module.visit_extends _ @top.bindProc tail
      rw [References.symbols_push,Symbols.entries_push] at append
      rw [append]
      exact Array.mem_append.mpr (.inl (Array.mem_push.mpr (.inr rfl)))
    have member : nf.symbol.value.function ∈ fs := by
      rw [layout]
      exact Array.mem_map.mpr ⟨_,mem,rfl⟩
    have same : (body.build (Semantics.moduleFrame (fun _ => 0)) source).describe =
        (body.build top native).describe :=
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
    have agreement : Binding fs q sf nf.symbol := {
      definition := by rw [srcKey,key,same]
      name := congrArg CdeTop.Link.Definition.name key
      params := congrArg CdeTop.Link.Definition.params key
      result := congrArg CdeTop.Link.Definition.result key
      inlineBody := by rw [value,key]; exact inlined
      emitted := by
        intro f hit
        rw [key] at hit
        have impl := CdeTop.Link.bind_value_of_ok (C := generator.target)
          (interpret := @Native.Generator.interpret generator) bound
        unfold Native.Generator.interpret at impl
        rw [show generator.leaf? = leaf? from rfl,hit] at impl
        have eq : f = nf.symbol.value.function := congrArg Native.Generator.Symbol.function (Except.ok.inj impl)
        exact eq.symm ▸ member }
    apply ih entry select (Symbols.push (p := q) srcRefs ref) (Symbols.push (p := q) refs nf)
      next _ _ tail
    · intro v i
      cases i with
      | here => exact refName
      | there j => exact refNames j
    · intro v i
      cases i with
      | here => simpa only [References.symbols,Symbols.push,refValue] using agreement
      | there j => exact prior j

/-- Executing a selected export agrees with the semantic linker, even when
other entries in the same module use loops, memory, or the stack. -/
theorem compileModule_correct {exports : List Prototype} (m : KernelModule exports) {name : String}
    (entry : Declared exports ⟨name,[.base .u64],.u64⟩) {α : Type} (select : References top exports → α)
    [CdeTop.CheckExport top α] {p : Program}
    (compiled : X64Cde.compileProgram (m.toModule top select) = .ok p)
    (fast : SelectedExport (p := ⟨name,[.base .u64],.u64⟩) (m.exportProcedure entry)) :
    ∃ fn, ((Semantics.runModule (Exports := fun C => CdeTop.Ref C [.base .u64] .u64)
      (m.exportProcedure entry)).map (fun ref => (ref.name, ref.symbol.value))) = .ok (name,fn) ∧
      Agrees p name fn := by
  obtain ⟨fs, ok, interp⟩ := CdeTop.exists_of_bind_eq_ok compiled
  obtain ⟨_,_,run,layout⟩ := entries_of_compile _ ok
  obtain ⟨fn,source,term,valid,obtainFn⟩ := linked_export m entry select (m.exportProcedure entry)
    (Symbols.empty _) (Symbols.empty _) (Semantics.LinkCursor.start m entry)
    (fun i => nomatch i) (fun i => nomatch i) run layout
  obtain ⟨f, member, hit⟩ := obtainFn fast
  rw [(prepare_ok.mp interp).1]
  exact ⟨fn, source, inline_correct valid hit member⟩

/-- Compose a source proof for one selected export with execution of the
actual program containing all the declarations. -/
theorem compileModule_spec {exports : List Prototype} (m : KernelModule exports) {name : String}
    (entry : Declared exports ⟨name,[.base .u64],.u64⟩) {α : Type} (select : References top exports → α)
    [CdeTop.CheckExport top α] {p : Program} (spec : UInt64 → UInt64)
    (compiled : X64Cde.compileProgram (m.toModule top select) = .ok p)
    (fast : SelectedExport (p := ⟨name,[.base .u64],.u64⟩) (m.exportProcedure entry))
    (correct : ∀ x, ((Semantics.runModule (Exports := fun C => CdeTop.Ref C [.base .u64] .u64)
      (m.exportProcedure entry)).map (fun ref => ref.symbol.value x)) = .ok (.ok (spec x))) :
    Implements p name spec := by
  obtain ⟨fn,linked,proof⟩ := compileModule_correct m entry select compiled fast
  apply proof.implements
  intro x
  specialize correct x
  cases h : Semantics.runModule (Exports := fun C => CdeTop.Ref C [.base .u64] .u64)
      (m.exportProcedure entry) with
  | error msg => rw [h] at linked; contradiction
  | ok ref =>
    rw [h] at linked correct
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj linked)
    exact Except.ok.inj correct

end LeanGen.X64.Leaf
