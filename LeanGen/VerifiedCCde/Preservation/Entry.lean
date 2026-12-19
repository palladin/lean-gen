import LeanGen.VerifiedCCde.Compiler

/-! The C function body in the checked translation unit comes from the same
builder run as the one used by the preservation proof. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast

theorem checked_ast {ast : LeanCFrontend.Ast.Program} {p : Checked} (h : check ast = .ok p) : p.ast = ast := by
  unfold check at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · cases h; rfl

theorem compiled_output {fs : Array Function} {u : Checked} (h : compile fs = .ok u) :
    translate fs = .ok u.ast ∧ localsFit u.ast := by
  unfold compile at h
  cases ht : translate fs with
  | error err => simp [ht, bind, Except.bind] at h
  | ok ast =>
    rw [ht] at h
    change (if localsFit ast then check ast else throw _) = _ at h
    split at h
    · rw [checked_ast (ast := ast) h]
      exact ⟨rfl,by assumption⟩
    · contradiction

theorem compiled_ast {fs : Array Function} {u : Checked} (h : compile fs = .ok u) :
    translate fs = .ok u.ast := (compiled_output h).1

def functionBody (c : Context) : FunctionBody :=
  { params := c.params, locals := c.locals, body := c.block.stmt }

def entry (name : String) (result : QualType) (c : Context) : FunctionDecl :=
  declaration name (.mk result (c.params.toList.map (·.incoming)) false true)
    (some (functionBody c))

def linked (p : LeanCFrontend.Ast.Program) (name : String) (result : QualType) (c : Context) : LeanCFrontend.Ast.Program :=
  let imports := c.imports.filter fun d =>
    !p.functions.any (fun prev => prev.name == d.name && prev.body.isNone && prev.type.same d.type)
  program ((p.functions ++ imports).push (entry name result c)) c.composites

theorem addEntry_ok {p q : LeanCFrontend.Ast.Program} {name : String} {ty : QualType} {build : Build Unit}
    (h : addEntry p name ty build = .ok q) :
    ∃ c, build { composites := p.composites } = .ok ((), c) ∧ q = linked p name ty c := by
  unfold addEntry at h
  cases hrun : build { composites := p.composites } with
  | error err => simp [hrun, bind, Except.bind] at h
  | ok pair =>
    obtain ⟨⟨⟩, c⟩ := pair
    rw [hrun] at h
    cases h
    exact ⟨c, rfl, rfl⟩

theorem compile_single {f : Function} {u : Checked} (h : compile #[f] = .ok u) :
    ∃ c, f.run {} = .ok ((), c) ∧
      u.ast = program (c.imports.push (entry f.name (scalar f.result) c)) c.composites := by
  have a := compiled_ast h
  rw [translate, show #[f] = #[].push f by rfl, Array.foldlM_push] at a
  simp only [Array.foldlM_empty, pure_bind, addFunction] at a
  obtain ⟨c, hrun, same⟩ := addEntry_ok a
  refine ⟨c, hrun, ?_⟩
  rw [same]
  have keep : c.imports.filter (fun _ => true) = c.imports := by
    apply Array.toList_inj.mp
    simp
  simp [linked, program, keep]

theorem compileKernel_body {ps : List CdeTop.Param} {r : Cde.Scalar} {p : CdeTop.Kernel ps r}
    {name : String} {u : Checked} (h : compileKernel name p = .ok u) :
    ∃ c, (p target).run {} = .ok ((), c) ∧
      u.ast = program (c.imports.push (entry name (scalar r) c)) c.composites :=
  compile_single (f := kernel name p) h

theorem compileMutArray_body {k r : Cde.Scalar} {p : CdeTop.MutArrayKernel k r}
    {name : String} {u : Checked} (h : compileMutArray name p = .ok u) :
    ∃ c, ((p.proc top).lower {}).run {} = .ok ((), c) ∧
      u.ast = program (c.imports.push (entry name (scalar r) c)) c.composites := by
  unfold compileMutArray compileWritable procedure at h
  simp only [bind, Except.bind] at h
  split at h
  · contradiction
  · rename_i f eq
    split at eq <;> cases eq
    exact compile_single h

/-- Later definitions may add prototypes and layouts but preserve all earlier
definitions in order. This applies to every function in a linked module. -/
theorem translate_member {fs : Array Function} {u : Checked} (h : compile fs = .ok u)
    {f : Function} (member : f ∈ fs) :
    ∃ (before : LeanCFrontend.Ast.Program) (c : Context),
      f.run { composites := before.composites } = .ok ((), c) ∧
      (linked before f.name (scalar f.result) c).functions.toList <+: u.ast.functions.toList := by
  suffices ∀ (xs : Array Function) (p : LeanCFrontend.Ast.Program), translate xs = .ok p → f ∈ xs →
      ∃ (before : LeanCFrontend.Ast.Program) (c : Context),
        f.run { composites := before.composites } = .ok ((), c) ∧
        (linked before f.name (scalar f.result) c).functions.toList <+: p.functions.toList from
    this fs u.ast (compiled_ast h) member
  intro xs
  rw [show xs = xs.toList.toArray by simp, ← List.reverse_reverse xs.toList]
  generalize xs.toList.reverse = ys
  induction ys with
  | nil => simp
  | cons last ys ih =>
    rw [List.reverse_cons, show (ys.reverse ++ [last]).toArray = ys.reverse.toArray.push last by
      apply Array.toList_inj.mp; simp]
    let initial := ys.reverse.toArray
    intro p ok mem
    rw [translate, Array.foldlM_push] at ok
    cases hx : translate initial with
    | error err =>
      unfold translate at hx
      rw [hx] at ok
      contradiction
    | ok prev =>
      have add : addFunction prev last = .ok p := by
        unfold translate at hx
        rw [hx] at ok
        exact ok
      obtain ⟨d, build, rfl⟩ := addEntry_ok (build := last.run) add
      rcases Array.mem_push.mp mem with old | rfl
      · obtain ⟨before, c, run, pre⟩ := ih prev hx old
        refine ⟨before, c, run, pre.trans ?_⟩
        simp [linked, program]
      · exact ⟨prev, d, build, List.prefix_refl _⟩

theorem compileModule_entries {α : Type} {m : top.Module α} [CdeTop.CheckExport top α]
    {u : Checked} (h : compileModule m = .ok u) :
    ∃ exports entries fs, m.link = .ok (exports, entries) ∧
      entries.mapM (fun e => match e.symbol.value with
        | .defined f => pure f
        | .imported name => throw s!"Cannot export imported symbol {name}") =
        (Except.ok fs : Except String (Array Function)) ∧ compile fs = .ok u := by
  unfold compileModule at h
  simp only [bind, Except.bind] at h
  split at h
  · contradiction
  · rename_i pair link
    obtain ⟨a, entries⟩ := pair
    split at h
    · contradiction
    · exact ⟨a, entries, _, link, by assumption, h⟩

end LeanGen.VerifiedCCde.Preservation
