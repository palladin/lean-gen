import LeanGen.Kraken.KernelPreservation
import LeanGen.Kraken.ModulePreservation
import LeanGen.Kraken.MutArrayPreservation

/-! Specialize compiler correctness to the actual Kraken image constructed by
the bounded runner. Execution here uses Kraken's unbounded step relation.
The runner handles numeric helpers at their entry points, so the direct
machine corollaries cover code without calls to those three helpers. -/

set_option autoImplicit false
namespace LeanGen.AArch64
open CdeTop (Param Kernel MutArrayKernel Declared Prototype References KernelModule)
open Preservation (Image RuntimeLinked RunsKernel Callee)

variable {p : Program} {fs : Module} {name : String} {ps : List Param} {k r : Cde.Scalar}

/-- The exact addresses, instructions and labels of the runner's executable. -/
def CodeLayout.Checked.runnerImage (h : CodeLayout.Checked p) : Image :=
  ⟨p ++ runtimeStubs, h.runner.layout ((hash (p ++ runtimeStubs)).toInt64 <<< 16)⟩

theorem CodeLayout.Checked.runner_eq (h : CodeLayout.Checked p) :
    Program.fakeLayout (p ++ runtimeStubs) = h.runnerImage.program.toExecutable :=
  h.runner.fakeLayout_eq

/-- User procedure calls and checked bounds failures are allowed.
The external arithmetic and conversion routines require separate contracts. -/
def NoNumericCalls (p : Program) : Prop :=
  instr (.BL (.label "lean_gen_cast")) ∉ p ∧
  instr (.BL (.label "lean_gen_f32")) ∉ p ∧
  instr (.BL (.label "lean_gen_f64")) ∉ p

-- Kraken derives BEq and DecidableEq separately for directives. Use the
-- equality decision so the test is justified by Lean's LawfulBEq instance.
instance (p : Program) : Decidable (NoNumericCalls p) := by
  letI : BEq Directive := instBEqOfDecidableEq
  unfold NoNumericCalls
  infer_instance

theorem CodeLayout.Checked.runtime (h : CodeLayout.Checked p) (closed : NoNumericCalls p) :
    RuntimeLinked h.runnerImage 0 := by
  have absent {name : String} (none : instr (.BL (.label name)) ∉ p) :
      instr (.BL (.label name)) ∉ h.runnerImage.program := by
    change instr (.BL (.label name)) ∉ p ++ runtimeStubs
    exact fun mem => (List.mem_append.mp mem).elim none (by simp [runtimeStubs, boundaryWord, instr])
  refine ⟨?_, fun _ hit => (absent closed.1 (List.mem_of_getElem? hit)).elim,
    fun _ hit => (absent closed.2.1 (List.mem_of_getElem? hit)).elim,
    fun _ hit => (absent closed.2.2 (List.mem_of_getElem? hit)).elim⟩
  intro _
  change "abort" ∈ Kraken.Program.labels (p ++ runtimeStubs)
  rw [Kraken.Program.labels, List.filterMap_append]
  exact List.mem_append.mpr (.inr (by decide))

/-- The standalone theorem at the runner's addresses with no external
layout proof or runtime stack reservation. -/
theorem compileKernel_image_correct (kernel : Kernel ps r)
    (compiled : KrakenCde.compileKernel name kernel = .ok fs)
    (closed : NoNumericCalls fs.program) :
    let m := (KrakenCde.compileKernel_layout compiled).runnerImage
    ∃ bytes, bytes ≤ 32784 ∧ bytes % 16 = 0 ∧ m.program[0]? = some (.label name) ∧
      RunsKernel (ps := ps) (k := r) m bytes 0 (Semantics.evalKernel kernel) := by
  have valid := KrakenCde.compileKernel_layout compiled
  obtain ⟨bytes, bound, aligned, run⟩ := compileKernel_correct kernel compiled
  obtain ⟨label, invoke⟩ := run valid.runnerImage runtimeStubs rfl
  exact ⟨bytes, bound, aligned, label, invoke 0 (valid.runtime closed)⟩

/-- The same placement for a borrowed array, including its final contents. -/
theorem compileMutArray_image_correct {f : Function} (kernel : MutArrayKernel k r)
    (compiled : KrakenCde.compileMutArray name kernel = .ok f)
    (closed : NoNumericCalls f.code) :
    let m := (KrakenCde.compileMutArray_layout compiled).runnerImage
    ∃ bytes, bytes ≤ 32784 ∧ bytes % 16 = 0 ∧ m.program[0]? = some (.label name) ∧
      RunsMutArray k r m 0 bytes 0 (Semantics.runMutArray kernel) := by
  have valid := KrakenCde.compileMutArray_layout compiled
  obtain ⟨bytes, bound, aligned, run⟩ := compileMutArray_correct kernel compiled
  obtain ⟨label, invoke⟩ := run valid.runnerImage 0 runtimeStubs (List.drop_zero ..)
  exact ⟨bytes, bound, aligned, label, invoke 0 (valid.runtime closed)⟩

/-- Every named procedure in the runner's image uses the semantic
definition associated with the same typed declaration. -/
theorem compileModule_image_correct {exports : List Prototype} (mod : KernelModule exports)
    {q : Prototype} (entry : Declared exports q) {α : Type} (select : References KrakenCde.top exports → α)
    [CdeTop.CheckExport KrakenCde.top α]
    (compiled : KrakenCde.compileModule (mod.toModule KrakenCde.top select) = .ok fs)
    (closed : NoNumericCalls fs.program) :
    let m := (KrakenCde.compileModule_layout compiled).runnerImage
    ∃ fn, ((Semantics.runModule (Exports := fun C => CdeTop.Ref C q.params q.result)
        (mod.exportProcedure entry)).map (fun ref => (ref.name, ref.symbol.value))) = .ok (q.name, fn) ∧
      ∃ need, need ≤ exports.length * 32784 ∧ need % 16 = 0 ∧
        ∀ bytes, need ≤ bytes → bytes ≤ 2^64 →
          Callee m bytes q.name q.params q.result (Semantics.applyInputs q.params fn) := by
  have valid := KrakenCde.compileModule_layout compiled
  obtain ⟨fn, linked, need, bound, aligned, run⟩ := compileModule_correct mod entry select compiled
  refine ⟨fn, linked, need, bound, aligned, ?_⟩
  intro bytes room fit
  exact run valid.runnerImage [] runtimeStubs rfl 0 bytes (valid.runtime closed) room fit

end LeanGen.AArch64
