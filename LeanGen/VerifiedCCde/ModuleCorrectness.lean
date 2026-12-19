import LeanGen.VerifiedCCde.Preservation.LinkProof
import LeanGen.VerifiedCCde.Preservation.Outcome

/-! The CdeTop module linker, the Lean evaluator and the checked C definitions.
A definition may call any preceding definition, with scalar and array arguments. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde
open CdeTop (KernelModule Prototype References Symbols)
open Preservation

variable {exports : List Prototype} {p : Prototype} {α : Type} {u : Checked}

/-- Every declared procedure agrees with the function obtained by the
semantic module runner, independently of how the exports are packaged. -/
theorem compileModule_correct (m : KernelModule exports) (idx : CdeTop.Declared exports p)
    (select : References top exports → α) [CdeTop.CheckExport top α]
    (compiled : compileModule (m.toModule top select) = .ok u) :
    ∃ fn, ((Semantics.runModule (Exports := fun C => CdeTop.Ref C p.params p.result)
        (m.exportProcedure idx)).map (fun ref => (ref.name,ref.symbol.value))) = .ok (p.name,fn) ∧
      ModuleAgrees u p.name p.params p.result (Semantics.applyInputs p.params fn) := by
  obtain ⟨_,_,_,run,checked,layout⟩ := moduleFunctions compiled
  exact linked_export m idx select (m.exportProcedure idx) checked
    (Symbols.empty _) (Symbols.empty _) (Semantics.LinkCursor.start m idx)
    (fun i => nomatch i) (fun i => nomatch i) run layout

/-- Each declared procedure has the same outcomes when run in the semantic
module and when executed in the checked C translation unit. -/
theorem compileModule_iff (m : KernelModule exports) (idx : CdeTop.Declared exports p)
    (select : References top exports → α) [CdeTop.CheckExport top α]
    (compiled : compileModule (m.toModule top select) = .ok u) :
    ∃ c, entry p.name (scalar p.result) c ∈ u.ast.functions ∧
      ∀ (xs : CdeTop.ProcArgs p.params) (E : VerifiedCC.C.EnvSpec) (f : Store),
        f.act.body = functionBody c → Inputs f 0 (Native.actuals p.params xs) →
        ModuleReady u ⟨u.source,E⟩ f → ∀ out,
        ((Semantics.runModule (Exports := fun C => CdeTop.Ref C p.params p.result)
          (m.exportProcedure idx)).map (fun ref => Semantics.applyInputs p.params ref.symbol.value xs)) =
          .ok out ↔ BodyRuns ⟨u.source,E⟩ (functionBody c) f out p.result id
            (fun _ d => Inputs d 0 (Native.actuals p.params xs)) := by
  obtain ⟨fn,linked,c,mem,run⟩ := compileModule_correct m idx select compiled
  refine ⟨c,mem,?_⟩
  intro xs E f body args pre out
  cases h : Semantics.runModule (Exports := fun C => CdeTop.Ref C p.params p.result)
      (m.exportProcedure idx) with
  | error msg => rw [h] at linked; contradiction
  | ok ref =>
    rw [h] at linked
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj linked)
    exact (Except.ok.injEq _ _).to_iff.trans ((run xs E f body args pre).scalar_iff out)

/-- A proof for an exported Lean procedure transfers through linking and compilation. -/
theorem compileModule_spec (m : KernelModule exports) (idx : CdeTop.Declared exports p)
    (select : References top exports → α) [CdeTop.CheckExport top α]
    (compiled : compileModule (m.toModule top select) = .ok u)
    (spec : CdeTop.ProcArgs p.params → p.result.denote)
    (correct : ∀ xs, ((Semantics.runModule (Exports := fun C => CdeTop.Ref C p.params p.result)
        (m.exportProcedure idx)).map (fun ref => Semantics.applyInputs p.params ref.symbol.value xs)) =
        .ok (.ok (spec xs))) :
    ModuleAgrees u p.name p.params p.result (fun xs => .ok (spec xs)) := by
  obtain ⟨c,mem,run⟩ := compileModule_iff m idx select compiled
  exact ⟨c,mem,fun xs E f body args pre => (run xs E f body args pre _).mp (correct xs)⟩

end LeanGen.VerifiedCCde
