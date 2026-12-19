import LeanGen.VerifiedCCde.Preservation.ModuleEnvironment

/-! A compiled definition has two uses. A caller can invoke it in an expression, and the same definition is an export at the body boundary. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Native (actuals dimensions)

def Callable (u : Checked) (name : String) (ps : List CdeTop.Param) (r : Cde.Scalar)
    (fn : Semantics.Function ps r) : Prop :=
  ∀ (xs : CdeTop.ProcArgs ps) (E : EnvSpec) (origin : Store), ModuleReady u ⟨u.source,E⟩ origin →
    ∀ f, Within ⟨u.source,E⟩ origin f → ∀ es, Passed ⟨u.source,E⟩ f (actuals ps xs) es →
      Invokes ⟨u.source,E⟩ f name r es (Semantics.applyInputs ps fn xs)

def ModuleAgrees (u : Checked) (name : String) (ps : List CdeTop.Param) (r : Cde.Scalar)
    (eval : CdeTop.ProcArgs ps → Except Semantics.Fault r.denote) : Prop :=
  ∃ c, entry name (scalar r) c ∈ u.ast.functions ∧
    ∀ (xs : CdeTop.ProcArgs ps) (E : EnvSpec) (f : Store), f.act.body = functionBody c →
      Inputs f 0 (actuals ps xs) → ModuleReady u ⟨u.source,E⟩ f →
      BodyRuns ⟨u.source,E⟩ (functionBody c) f (eval xs) r id (fun _ d => Inputs d 0 (actuals ps xs))

def imports (u : Checked) (fs : Array Function) (env : Cde.Dim.Env) : Relation env where
  exp _ _ _ _ := False
  stm _ _ _ _ := False
  proc _ _ _ _ := False
  symbol ps r a b := ∃ fn, b = Symbol.defined fn ∧ (Rendered u fs → Callable u fn.name ps r a)

def Generated (u : Checked) (fs : Array Function) (ps : List CdeTop.Param) (r : Cde.Scalar)
    (fn : Function) (src : Semantics.Function ps r) : Prop :=
  fn.result = r ∧ ∀ cs c, fn.run { composites := cs } = .ok ((),c) → ∀ xs,
    Entry (dimensions ps xs) r (imports u fs _) { composites := cs } (actuals ps xs)
      (Semantics.applyInputs ps src xs) c

variable {u : Checked} {ps : List CdeTop.Param} {r : Cde.Scalar}
    {fn : Function} {src : Semantics.Function ps r} {env : Cde.Dim.Env}
    {fs : Array Function} {cs : Array Composite} {c : Context}
    {origin f : Store} {E : EnvSpec}

theorem imports.none : NoVariables (imports u fs env) := fun h => h

theorem imports.defined : Defined (imports u fs env) := by
  rintro _ _ _ _ ⟨fn,h,_⟩
  exact ⟨fn,h⟩

theorem imports.calls (draw : Rendered u fs) (ready : ModuleReady u ⟨u.source,E⟩ origin)
    (here : Within ⟨u.source,E⟩ origin f) :
    Calls ⟨u.source,E⟩ (Working ⟨u.source,E⟩ f.mem.next f) (imports u fs env) := by
  rintro _ _ _ _ ⟨fn,h,call⟩
  exact ⟨fn,h,fun _ work xs => call draw xs E origin ready _ (here.working work)⟩

theorem Generated.grows (gen : Generated u fs ps r fn src) : PreservesLayouts fn := by
  intro cs c build
  exact (gen.2 cs c build (initArgs ps)).layouts imports.none imports.defined

theorem EmittedFunction.fit (loc : EmittedFunction u.ast fn cs c)
    (compiled : compile fs = .ok u) (here : Within ⟨u.source,E⟩ origin f) :
    LayoutsFit f ⟨u.source,E⟩ c := by
  change ∀ v ∈ c.locals, localFits (u.source.comps f.act.unit) v
  rw [here.unit]
  exact checked_locals compiled (body := functionBody c) loc.member rfl

theorem EmittedFunction.callable (loc : EmittedFunction u.ast fn cs c)
    (gen : Generated u fs ps r fn src) (compiled : compile fs = .ok u) (draw : Rendered u fs) :
    Callable u fn.name ps r src := by
  intro xs E origin ready f here es pass ec k stk hc
  obtain ⟨b,site⟩ := loc.site ready here
  obtain ⟨as,packet,types,values⟩ := pass.packet
  have procedure := gen.2 cs c loc.build xs
  have params := procedure.params imports.none imports.defined packet
  have sig : (entry fn.name (scalar fn.result) c).type =
      FunType.mk (scalar r) (as.map Argument.type) false true := by
    change FunType.mk _ (c.params.toList.map (·.incoming)) false true = _
    rw [params,Argument.incoming,gen.1]
  unfold callNode
  rw [types,← sig]
  refine site.invoke (args := es.toArray) (as := as) (r := r) rfl here.active.memory sig params
    packet.passable ?_ ?_ ?_ hc
  · rw [List.toList_toArray]; exact types
  · rw [List.toList_toArray]; exact values
  intro g ids placed
  have current := here.placed placed
  let M : Session := ⟨⟨u.source,E⟩,rfl,g.mem.next,g,c,loc.runtime ready current⟩
  refine procedure.framed (M := M) imports.none (imports.calls draw ready current)
    packet placed.stored ?_ rfl placed.active placed.body ?_ (loc.fit compiled current)
  · intro j blk found
    have lt : j < f.mem.next := Nat.lt_of_not_ge fun le => by
      rw [here.active.memory.bounded j le] at found; cases found
    exact ⟨Nat.lt_of_lt_of_le lt placed.next,(placed.blocks j lt).trans found⟩
  · change List.IsPrefix c.composites.toList (u.source.comps g.act.unit).toList
    rw [current.unit]
    exact loc.layouts

theorem EmittedFunction.agrees (loc : EmittedFunction u.ast fn cs c)
    (gen : Generated u fs ps r fn src) (compiled : compile fs = .ok u) (draw : Rendered u fs) :
    ModuleAgrees u fn.name ps r (Semantics.applyInputs ps src) := by
  refine ⟨c,by rw [← gen.1]; exact loc.member,?_⟩
  intro xs E f body args ready
  let M : Session := ⟨⟨u.source,E⟩,rfl,f.mem.next,f,c,loc.runtime ready ready.start⟩
  refine (gen.2 cs c loc.build xs).exported (M := M) imports.none
    (imports.calls draw ready ready.start) (args.supplied ?_) ready.activation body ?_
    (loc.fit compiled ready.start)
  · intro j blk found
    exact Nat.lt_of_not_ge fun le => by
      rw [ready.activation.memory.bounded j le] at found; cases found
  · change List.IsPrefix c.composites.toList (u.source.comps f.act.unit).toList
    rw [ready.unit]
    exact loc.layouts

end LeanGen.VerifiedCCde.Preservation
