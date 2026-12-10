import LeanGen.Semantics.Proc

/-! Following the same declaration prefix through source linking, dimension specialization and export lookup. -/

set_option autoImplicit false
namespace LeanGen.Semantics
open CdeTop (Prototype Declared Declarations Symbols References)

abbrev Keeps (before after : Definitions) :=
  ∀ {i : Nat} {e : CdeTop.Entry Linked}, before[i]? = some e → after[i]? = some e

private theorem Keeps.pop {before after : Definitions} {f : CdeTop.Entry Linked} (h : Keeps (before.push f) after) :
    Keeps before after := by
  intro i e found
  obtain ⟨hi,rfl⟩ := Array.getElem?_eq_some_iff.mp found
  exact h (Array.getElem?_push_lt hi)

abbrev ExportBuilder (p : Prototype) := (C : CdeTop) → C.Module (CdeTop.Ref C p.params p.result)
abbrev SourceRefs := References (moduleFrame (fun _ => 0))

private def inFrame {scope : List Prototype} (refs : SourceRefs scope) (env : Cde.Dim.Env) (defs : Definitions) :
    References (moduleFrame env defs) scope := fun {_} i => (refs i).reframe rfl

private theorem inFrame_empty (env : Cde.Dim.Env) (defs : Definitions) :
    @inFrame [] (Symbols.empty _) env defs = @Symbols.empty _ := by funext p i; cases i

private theorem inFrame_push {scope : List Prototype} {q : Prototype} (refs : SourceRefs scope)
    (f : CdeTop.Ref (moduleFrame (fun _ => 0)) q.params q.result) (env : Cde.Dim.Env) (defs : Definitions) :
    @inFrame _ (Symbols.push (p := q) refs f) env defs =
      @Symbols.push _ _ q (inFrame refs env defs) (f.reframe rfl) := by
  funext p i
  cases i <;> rfl

/-- At each declaration the runner has consumed exactly the preceding bindings.
Specialization may later use a longer prefix and a different dimension environment. -/
structure LinkCursor {scope exports : List Prototype} {p : Prototype}
    (program : ExportBuilder p) (m : Declarations scope exports) (entry : Declared exports p)
    (previous : SourceRefs scope) : Prop where
  locate {ps : List CdeTop.Param} {r : Cde.Scalar} (env : Cde.Dim.Env) (defs : Definitions)
      (kept : Keeps (Symbols.entries scope (References.symbols previous)) defs) (name : String) :
    (program (moduleFrame env defs)).procedureAfter (ps := ps) (r := r) defs name =
      CdeTop.Module.procedureAfter.visit defs name (m.selected entry (moduleFrame env defs) (inFrame previous env defs))
        (Symbols.entries scope (References.symbols previous)).size
  first :
    (program (moduleFrame (fun _ => 0))).linkWith (@bindDefinition _ program) =
      CdeTop.Module.linkWith.visit (@bindDefinition _ program)
        (m.selected entry (moduleFrame (fun _ => 0)) previous) (Symbols.entries scope (References.symbols previous))
  replay (defs : Definitions) (kept : Keeps (Symbols.entries scope (References.symbols previous)) defs) :
    (program (moduleFrame (fun _ => 0) defs)).linkWith (fun sc n _ => linkedAt defs sc.size n) =
      CdeTop.Module.linkWith.visit (fun sc n _ => linkedAt defs sc.size n)
        (m.selected entry (moduleFrame (fun _ => 0) defs) (inFrame previous (fun _ => 0) defs))
        (Symbols.entries scope (References.symbols previous))

theorem LinkCursor.start {exports : List Prototype} {p : Prototype}
    (m : CdeTop.KernelModule exports) (entry : Declared exports p) :
    LinkCursor (m.exportProcedure entry) m entry (Symbols.empty _) := by
  constructor
  · intro ps r env defs kept name
    rw [inFrame_empty]
    rfl
  · rfl
  · intro defs kept
    rw [inFrame_empty]
    rfl

variable {scope exports : List Prototype} {p q : Prototype} {program : ExportBuilder p}
variable {entry : Declared exports p} {body : CdeTop.OpenKernel scope q.params q.result}
variable {rest : Declarations (q :: scope) exports} {prev : SourceRefs scope}

theorem LinkCursor.here (cur : LinkCursor program (.define q body rest) entry prev) (env : Cde.Dim.Env) :
    let defs := Symbols.entries scope (References.symbols prev)
    (program (moduleFrame env defs)).procedureAfter (ps := q.params) (r := q.result) defs q.name =
      .ok (body.build (moduleFrame env defs) (References.symbols prev)) := by
  dsimp only
  rw [cur.locate env _ (fun h => h) q.name]
  exact CdeTop.Module.after_define_here ..

theorem LinkCursor.next (cur : LinkCursor program (.define q body rest) entry prev)
    (fresh : (Symbols.entries scope (References.symbols prev)).any (·.name == q.name) = false)
    (f : CdeTop.Ref (moduleFrame (fun _ => 0)) q.params q.result) (named : f.name = q.name)
    (bound : bindDefinition program (Symbols.entries scope (References.symbols prev)) q.name
      (body.build (moduleFrame (fun _ => 0)) (References.symbols prev)) = .ok f.symbol) :
    LinkCursor program rest entry (Symbols.push (p := q) prev f) := by
  let prior := Symbols.entries scope (References.symbols prev)
  constructor
  · intro ps r env defs kept name
    simp only [References.symbols_push,Symbols.entries_push] at kept
    rw [cur.locate env defs (Keeps.pop kept) name,inFrame_push,References.symbols_push,Symbols.entries_push,Array.size_push]
    have slot : defs[prior.size]? = some ⟨q.name,f.symbol⟩ := kept Array.getElem?_push_size
    let C := moduleFrame env defs
    have advance := CdeTop.Module.after_define_next (qs := ps) (v := r) C q.name
      (body.build C (References.symbols prev))
      (fun ref => rest.selected entry C (Symbols.push (p := q) (inFrame prev env defs) ref))
      defs prior.size (f.reframe rfl) named slot name
    with_unfolding_all exact advance
  · rw [cur.first,References.symbols_push,Symbols.entries_push]
    exact CdeTop.Module.visit_define_next (moduleFrame (fun _ => 0)) q.name
      (body.build _ (References.symbols prev)) _ (@bindDefinition _ program) _ fresh f named bound
  · intro defs kept
    simp only [References.symbols_push,Symbols.entries_push] at kept
    rw [cur.replay defs (Keeps.pop kept),inFrame_push,References.symbols_push,Symbols.entries_push]
    have slot : defs[prior.size]? = some ⟨q.name,f.symbol⟩ := kept Array.getElem?_push_size
    have linked : linkedAt defs prior.size q.name = .ok f.symbol := linkedAt_of_index slot
    let C := moduleFrame (fun _ => 0) defs
    exact CdeTop.Module.visit_define_next C q.name (body.build C (References.symbols prev))
      (fun ref => rest.selected entry C (Symbols.push (p := q) (inFrame prev (fun _ => 0) defs) ref))
      (fun sc n _ => linkedAt defs sc.size n) prior fresh (f.reframe rfl) named linked

theorem LinkCursor.finish {scope : List Prototype} {p : Prototype} {program : ExportBuilder p}
    {entry : Declared scope p} {prev : SourceRefs scope}
    (cur : LinkCursor program .done entry prev) (exportName : (prev entry).name = p.name)
    (named : (prev entry).symbol.definition.name = p.name) :
    ((runModule (Exports := fun C => CdeTop.Ref C p.params p.result) program).map
      (fun f => (f.name,f.symbol.value))) = .ok (p.name,(prev entry).symbol.value) := by
  let defs := Symbols.entries scope (References.symbols prev)
  have built := cur.first
  have replay := cur.replay defs (fun h => h)
  rw [← exportName]
  apply runModule_ref_of_visits program defs built replay
  change ((prev entry).name == (prev entry).symbol.definition.name &&
    CdeTop.Link.contains defs (prev entry).symbol.definition) = true
  rw [exportName,named]
  simp only [beq_self_eq_true, Bool.true_and]
  apply Array.any_eq_true'.mpr
  exact ⟨_,Symbols.mem_entries (References.symbols prev) entry,by simp [References.symbols,named]⟩

end LeanGen.Semantics
