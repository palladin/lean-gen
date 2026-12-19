import LeanGen.VerifiedCCde.Collection
import LeanGen.VerifiedCCde.WritableCorrectness
import LeanGen.VerifiedCCde.Preservation.LinkDefinitions

/-! Correctness of independently defined kernels compiled into one C file.
The members of a collection can have different signatures and can share
imports and composite layouts. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde
open VerifiedCC.C Preservation
open Native (actuals dimensions)
open CdeTop (Param ProcArgs)

variable {u : Checked} {ps : List Param} {r k : Cde.Scalar} {name : String}
    {fn : Function} {fs : Array Function}

/-- Each exported name occurs in the checked tree and has exactly the
outcomes of its own semantic procedure on every valid invocation. -/
def Export.Agrees (u : Checked) : Export → Prop
  | .kernel (ps := ps) (r := r) name p =>
    ∃ src, Semantics.runProc name (fun C => p C) = .ok src ∧
      ∃ c, entry name (scalar r) c ∈ u.ast.functions ∧
        ∀ (xs : ProcArgs ps) (E : EnvSpec) (f : Store), f.act.body = functionBody c →
          Inputs f 0 (actuals ps xs) → ModuleReady u ⟨u.source,E⟩ f → ∀ out,
          Semantics.applyInputs ps src xs = out ↔
            BodyRuns ⟨u.source,E⟩ (functionBody c) f out r id (fun _ d => Inputs d 0 (actuals ps xs))
  | .writable (ps := ps) (k := k) (r := r) name p =>
    ∃ src, Semantics.runProc name p = .ok src ∧
      ∃ c, entry name (scalar r) c ∈ u.ast.functions ∧
        ∀ (xs : ProcArgs ps) (ys : Array k.denote) (E : EnvSpec) (f : Store) data,
          f.act.body = functionBody c → ReadOnly f.mem.next data f 0 (actuals ps xs) →
          Mutable f (afterInputs 0 (actuals ps xs)) k ys data → ModuleReady u ⟨u.source,E⟩ f → ∀ out,
          Semantics.applyWritable ps src xs ys = out ↔
            BodyRuns ⟨u.source,E⟩ (functionBody c) f out r Prod.fst
              (fun x d => Inputs d 0 (actuals ps xs) ∧
                Mutable d (afterInputs 0 (actuals ps xs)) k x.2 data)

private def Translated (e : Export) (fn : Function) :=
  PreservesLayouts fn ∧ ∀ {fs u}, compile fs = .ok u → fn ∈ fs → Rendered u fs → e.Agrees u

private theorem kernel_translated {build : (C : CdeTop.Operations) → C.Proc ps r}
    (valid : CdeTop.Operations.BuiltFromOperations build) (ok : procedure name (build top) = .ok fn) :
    Translated (.kernel name build) fn := by
  let p : CdeTop.Kernel ps r := ⟨build,valid⟩
  unfold procedure at ok
  obtain ⟨⟨⟩,checked,eq⟩ := CdeTop.exists_of_bind_eq_ok ok
  cases eq
  have linked : Semantics.runKernel name p = .ok (Semantics.kernelFunction p) := by
    apply Semantics.runKernel_of_validate
    change CdeTop.Link.validate _ _ _ _ (p top).describe = _ at checked
    unfold top at checked
    rw [funext (Semantics.describeKernel_eq p (fun _ => 0) (B := target) (vars := _) (link := _))]
    exact checked
  have gen (u : Checked) (fs : Array Function) :
      Generated u fs ps r ⟨name,r,((p top).lower {}).run⟩ (Semantics.kernelFunction p) := by
    refine ⟨rfl,?_⟩
    intro cs c code xs
    unfold top at code
    rw [CdeTop.Link.lower_kernel] at code
    rw [Semantics.applyInputs_kernelFunction]
    exact specialize ps xs #[] (s := {composites := cs}) rfl (fun _ => rfl)
      (p.construction _ _ (imports u fs (dimensions ps xs))) code
  constructor
  · intro cs c code
    change ((p top).lower {}).run {composites := cs} = _ at code
    unfold top at code
    rw [CdeTop.Link.lower_kernel] at code
    let xs := initArgs ps
    exact (specialize ps xs #[] (s := {composites := cs}) rfl (fun _ => rfl)
      (p.construction _ _ (empty (dimensions ps xs))) code).layouts
        (fun h => False.elim h) (fun h => False.elim h)
  · intro fs u compiled mem draw
    obtain ⟨_,_,loc⟩ := draw _ mem
    obtain ⟨c,member,run⟩ := loc.agrees (gen u fs) compiled draw
    exact ⟨_,linked,c,member,fun xs E f body args pre => (run xs E f body args pre).scalar_iff⟩

private theorem writable_translated {p : (C : CdeTop) → C.Proc ps r (some k)}
    (valid : CdeTop.BuiltWritable p) (ok : procedure name (p top) = .ok fn) :
    Translated (.writable name p) fn := by
  unfold procedure at ok
  obtain ⟨⟨⟩,checked,eq⟩ := CdeTop.exists_of_bind_eq_ok ok
  cases eq
  unfold top at checked
  obtain ⟨src,linked,derives⟩ := Semantics.runProc_writable valid checked
  have gen (cs : Array LeanCFrontend.Ast.Composite) (c : Context)
      (code : ((p top).lower {}).run {composites := cs} = .ok ((),c))
      (xs : ProcArgs ps) (ys : Array k.denote) :
      WritableEntry (Semantics.writableEnv ps xs ys.size) k r (empty _) {composites := cs}
        (actuals ps xs) ys (Semantics.applyWritable ps src xs ys) c := by
    obtain ⟨a,derivation,eval⟩ := derives xs ys (empty _)
    rw [eval]
    unfold top at code
    rw [CdeTop.Link.lower_writable valid] at code
    exact openWritable ps xs ys #[] (s := {composites := cs}) rfl (fun _ => rfl) derivation code
  constructor
  · intro cs c code
    obtain ⟨_,s,formals,_,_,_,derivation,_,gen⟩ := gen cs c code (initArgs ps) #[]
    have grow : Growth (pushArray s k) c :=
      static derivation ((formals.fixed (.empty _)).bind _ _) gen
    change List.IsPrefix ({ composites := cs } : Context).composites.toList c.composites.toList
    rw [formals.layouts]
    exact grow.layouts
  · intro fs u compiled mem draw
    obtain ⟨cs,c,loc⟩ := draw _ mem
    refine ⟨src,linked,c,loc.member,?_⟩
    intro xs ys E f data body inputs output ready out
    let M : Session := ⟨⟨u.source,E⟩,rfl,f.mem.next,f,c,loc.runtime ready ready.start⟩
    have table : List.IsPrefix M.final.composites.toList M.layouts.toList := by
      change List.IsPrefix c.composites.toList (u.source.comps f.act.unit).toList
      rw [ready.unit]
      exact loc.layouts
    have run := (gen cs c loc.build xs ys).runs (M := M) inputs output ready.activation
      rfl body table (loc.fit compiled ready.start)
    exact ⟨fun eq => eq ▸ run, fun h =>
      run.unique h (fun _ _ _ eq a b => Prod.ext eq (a.2.unique b.2))⟩

private theorem translated {e : Export} (valid : e.valid) (ok : e.build = .ok fn) :
    Translated e fn := by
  cases e with
  | kernel name p => exact kernel_translated (name := name) (build := p) valid ok
  | writable name p => exact writable_translated (name := name) (p := p) valid ok

/-- Every member of a successfully compiled collection agrees with its
semantic interpreter in the shared C translation unit. -/
theorem compileCollection_correct {entries : Array Export}
    (valid : ∀ e ∈ entries, e.valid) (compiled : compileCollection entries = .ok u) :
    ∀ e ∈ entries, e.Agrees u := by
  obtain ⟨fs,mapped,ok⟩ := CdeTop.exists_of_bind_eq_ok compiled
  obtain ⟨image,all⟩ := mapM_members mapped
  have draw := rendered ok (by
    intro fn mem
    obtain ⟨e,member,build⟩ := (image fn).mp mem
    exact (translated (valid e member) build).1)
  intro e mem
  obtain ⟨fn,member,build⟩ := all e mem
  exact (translated (valid e mem) build).2 ok member draw

end LeanGen.VerifiedCCde
