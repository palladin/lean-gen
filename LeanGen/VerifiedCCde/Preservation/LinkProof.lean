import LeanGen.Semantics.ModuleReplay
import LeanGen.VerifiedCCde.Preservation.LinkDefinitions

/-! Induction over the typed declaration sequence. Each new function can use the call theorem for every earlier definition. The complete table supplies their shared layouts. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open CdeTop (Symbols Prototype Declarations OpenKernel References)

private structure Related (u : Checked) (fs : Array Function) (p : Prototype)
    (source : Semantics.Linked p.params p.result) (dest : top.Symbol p.params p.result) : Prop where
  key : source.definition = dest.definition
  name : dest.definition.name = p.name
  compiled : ∃ f, dest.value = Symbol.defined f ∧ f.name = p.name ∧ f ∈ fs ∧
    Generated u fs p.params p.result f source.value

private abbrev Prior (u : Checked) (fs : Array Function) {scope : List Prototype}
    (source : Symbols Semantics.Linked scope) (dest : Symbols top.Symbol scope) :=
  ∀ {p : Prototype} (i : CdeTop.Declared scope p), Related u fs p (source i) (dest i)

variable {u : Checked} {fs : Array Function} {scope : List Prototype}
    {source : Symbols Semantics.Linked scope} {dest : Symbols top.Symbol scope}

private theorem definitions_rendered (compiled : compile fs = .ok u)
    (prior : Prior u fs source dest)
    (layout : ∀ fn, fn ∈ fs ↔ ∃ e ∈ Symbols.entries scope dest, exportFunction e = .ok fn) :
    Rendered u fs := by
  apply rendered compiled
  intro fn member
  obtain ⟨e,mem,eq⟩ := (layout fn).mp member
  obtain ⟨p,i,rfl⟩ := Symbols.of_mem_entries dest mem
  obtain ⟨f,val,_,_,proof⟩ := (prior i).compiled
  unfold exportFunction at eq
  dsimp only at eq
  rw [val] at eq
  cases eq
  exact proof.grows

private theorem generated_open {q : Prototype} (body : OpenKernel scope q.params q.result)
    (compiled : compile fs = .ok u) (prior : Prior u fs source dest) :
    Generated u fs q.params q.result (openBody q.name body dest) (Semantics.openFunction body source) := by
  refine ⟨rfl,?_⟩
  intro cs c build xs
  let env := Native.dimensions q.params xs
  have paired := body.construction (Semantics.kernelOperations env) target.toOperations (imports u fs env)
    (fun {_} i => (source i).value) (fun {_} i => (dest i).value) (fun i => by
      obtain ⟨f,eq,_,mem,gen⟩ := (prior i).compiled
      refine ⟨f,eq,fun draw => ?_⟩
      obtain ⟨_,_,loc⟩ := draw f mem
      exact loc.callable gen compiled draw)
  unfold Semantics.openFunction
  rw [Semantics.applyInputs_procedureFunction]
  exact specialize q.params xs #[] (s := {composites := cs}) rfl (fun _ => rfl) paired build

theorem linked_export {exports : List Prototype} {p : Prototype} {α : Type}
    (m : Declarations scope exports) (idx : CdeTop.Declared exports p) (select : References top exports → α)
    (program : Semantics.ExportBuilder p) (compiled : compile fs = .ok u)
    (srcRefs : Semantics.SourceRefs scope) (refs : References top scope)
    (cur : Semantics.LinkCursor program m idx srcRefs)
    (names : ∀ {q} (i : CdeTop.Declared scope q), (srcRefs i).name = q.name)
    (prior : Prior u fs (References.symbols srcRefs) (References.symbols refs))
    {out : α} {all : Definitions}
    (run : CdeTop.Module.linkWith.visit @top.bindProc (m.build top refs select)
      (Symbols.entries scope (References.symbols refs)) = .ok (out,all))
    (layout : ∀ fn, fn ∈ fs ↔ ∃ e ∈ all, exportFunction e = .ok fn) :
    ∃ fn, ((Semantics.runModule (Exports := fun C => CdeTop.Ref C p.params p.result) program).map
      (fun ref => (ref.name,ref.symbol.value))) = .ok (p.name,fn) ∧
      ModuleAgrees u p.name p.params p.result (Semantics.applyInputs p.params fn) := by
  induction m with
  | done =>
    cases run
    have draw := definitions_rendered compiled prior layout
    have e := prior idx
    obtain ⟨f,_,named,mem,gen⟩ := e.compiled
    obtain ⟨_,_,loc⟩ := draw f mem
    refine ⟨_,cur.finish (names idx) ((congrArg CdeTop.Link.Definition.name e.key).trans e.name),?_⟩
    rw [← named]
    exact loc.agrees gen compiled draw
  | define q body rest ih =>
    let source : Symbols Semantics.Linked _ := References.symbols srcRefs
    let dest : Symbols top.Symbol _ := References.symbols refs
    obtain ⟨fresh,nf,_,bound,tail⟩ := Declarations.visit_define_ok top body rest @refs select
      @top.bindProc run
    obtain ⟨checked,key,code⟩ := bound_open body @dest bound
    have mem : ⟨q.name,nf.symbol⟩ ∈ all := by
      obtain ⟨suffix,append⟩ := CdeTop.Module.visit_extends _ @top.bindProc tail
      rw [References.symbols_push,Symbols.entries_push] at append
      rw [append]
      exact Array.mem_append.mpr (.inl (Array.mem_push.mpr (.inr rfl)))
    have member : openBody q.name body dest ∈ fs := by
      refine (layout _).mpr ⟨_,mem,?_⟩
      unfold exportFunction
      dsimp only
      rw [code]
      rfl
    have same : (body.build (Semantics.moduleFrame (fun _ => 0)) source).describe =
        (body.build top dest).describe :=
      funext (Semantics.describeOpen_eq body @source @dest (fun i => (prior i).key))
    have valid : CdeTop.Link.validate (CdeTop.Link.contains (Symbols.entries _ source)) q.name q.params q.result
        (body.build (Semantics.moduleFrame (fun _ => 0)) source).describe = .ok () := by
      rw [same,CdeTop.Link.contains_eq source dest (fun i => (prior i).key)]
      exact checked
    obtain ⟨sf,linked,value,srcKey⟩ := Semantics.bindDefinition_open program body @source q.name _ cur.here valid
    have srcFresh := (Symbols.any_name_eq source dest _).trans fresh
    obtain ⟨ref,refName,refValue,_⟩ := CdeTop.Module.ref_of_binding (Semantics.moduleFrame (fun _ => 0))
      q.name (body.build _ source) (@Semantics.bindDefinition _ program) _ srcFresh linked
    have next := cur.next srcFresh ref refName (by rwa [refValue])
    have agreement : Related u fs q sf nf.symbol := by
      refine ⟨by rw [srcKey,key,same],congrArg CdeTop.Link.Definition.name key,
        _,code,rfl,member,?_⟩
      rw [value]
      exact generated_open (q := q) body compiled prior
    apply ih idx select (Symbols.push (p := q) srcRefs ref) (Symbols.push (p := q) refs nf)
      next _ _ tail
    · intro v i
      cases i with
      | here => exact refName
      | there j => exact names j
    · intro v i
      cases i with
      | here => simpa only [References.symbols,Symbols.push,refValue] using agreement
      | there j => exact prior j

end LeanGen.VerifiedCCde.Preservation
