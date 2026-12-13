import LeanGen.Kraken.KernelPreservation
import LeanGen.Kraken.ModulePreservation
import LeanGen.Kraken.MutArrayPreservation

/-! Specialize compiler correctness to the actual Kraken image constructed by
the bounded runner. The unbounded relation includes the three external
operations implemented by the runner. Ordinary steps use Kraken. -/

set_option autoImplicit false
namespace LeanGen.AArch64
open CdeTop (Param Kernel MutArrayKernel Declared Prototype References KernelModule)
open Preservation (Image Mode NumericHelper RuntimeLinked RunsKernel Callee)
open Kraken.AArch64.AAPCS64

variable {p : Program} {fs : Module} {name : String} {ps : List Param} {k r : Cde.Scalar}

/-- The exact addresses, instructions and labels of the runner's executable. -/
def CodeLayout.Checked.runnerImage (h : CodeLayout.Checked p) : Image :=
  ⟨p ++ runtimeStubs, h.runner.layout ((hash (p ++ runtimeStubs)).toInt64 <<< 16), .runner⟩

theorem CodeLayout.Checked.runner_eq (h : CodeLayout.Checked p) :
    Program.fakeLayout (p ++ runtimeStubs) = h.runnerImage.program.toExecutable :=
  h.runner.fakeLayout_eq

namespace CodeLayout.Checked

variable {m : Image} {k : Nat} {s : MachineState} {P : MachineState → Prop}
    (h : CodeLayout.Checked p)

private theorem next_pc {d : Directive} (atIndex : m.program[k]? = some d) :
    m.pc (k+1) = m.pc k + .ofNat (m.layout.size k) := by
  have item : m.program.toExecutable.program[k]? = some
      { directive := d, size := m.layout.size k } := by
    simp [Kraken.Layout.apply_getElem?, atIndex]
  exact m.program.toExecutable.addrOf_succ item

private theorem cannot_step (atIndex : m.program[k]? = some boundaryWord)
    (step : step1 m.program.toExecutable s P) : s.pc ≠ m.pc k := by
  rintro pc
  have size : m.layout.size k = 4 := by rw [Kraken.Layout.size, atIndex]; rfl
  letI := m.program.toExecutable.labels
  unfold step1 Executable.step at step
  dsimp only at step
  rw [pc, Directives.interp_directivesAtAddress_of_zeroSizePrefix
    (Kraken.Program.directivesAtAddress_addrOf m.program atIndex (by omega))] at step
  simp only [Directives.interp, boundaryWord, Directive.interp, Kraken.Effects.All] at step

private theorem label_pc (label : m.program[k]? = some (.label name)) :
    m.pc (k+1) = m.pc k := by
  have size : m.layout.size k = 0 := by rw [Kraken.Layout.size, label]
  rw [next_pc label, size, show Int64.ofNat 0 = 0 from rfl, Int64.add_zero]

private theorem suffix (i : Nat) :
    h.runnerImage.program[p.length+i]? = runtimeStubs[i]? := by
  change (p ++ runtimeStubs)[p.length+i]? = _
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

abbrev addr (i : Nat) := h.runnerImage.pc (p.length+i)

theorem boundary {i : Nat} (label : runtimeStubs[i]? = some (.label name)) :
    h.runnerImage.program.toExecutable.labels.label? name = some (h.addr (i+1)) := by
  have placed := (h.suffix i).trans label
  rw [Image.resolve placed, ← label_pc placed]
  rfl

/-- A nonempty word separates its address from every later directive.
Kraken's layout bound rules out wrapping back to the same address. -/
private theorem word_before {i j : Nat} (placed : m.program[i]? = some boundaryWord)
    (lt : i < j) : m.pc i ≠ m.pc j := by
  intro eq
  let e := m.program.toExecutable
  have size : m.layout.size i = 4 := by
    rw [Kraken.Layout.size, placed]; rfl
  have item : e.program[i]? = some { directive := boundaryWord, size := 4 } := by
    simp [e, Kraken.Layout.apply_getElem?, placed, size]
  have same := Kraken.Program.sizeBefore_eq_of_addrOf_eq m.program eq
  have order : e.sizeBefore (i+1) ≤ e.sizeBefore j :=
    e.sizeBefore_mono (by omega)
  rw [e.sizeBefore_succ item] at order
  change e.sizeBefore i + 4 ≤ e.sizeBefore j at order
  change e.sizeBefore i = e.sizeBefore j at same
  omega

theorem distinct {i j : Nat} (word : runtimeStubs[i]? = some boundaryWord)
    (lt : i < j) : h.addr i ≠ h.addr j :=
  word_before ((h.suffix i).trans word) (by omega)

theorem blocked {i : Nat} (word : runtimeStubs[i]? = some boundaryWord)
    (step : step1 h.runnerImage.program.toExecutable s P) : s.pc ≠ h.addr i :=
  cannot_step ((h.suffix i).trans word) step

theorem inactive {i : Nat} (label : runtimeStubs[i]? = some (.label name))
    (word : runtimeStubs[i+1]? = some boundaryWord)
    (step : step1 h.runnerImage.program.toExecutable s P) :
    h.runnerImage.program.toExecutable.labels.label? name ≠ some s.pc := by
  rw [h.boundary label]
  exact fun eq => h.blocked word step (Option.some.inj eq.symm)

end CodeLayout.Checked

namespace Preservation.NumericHelper

/-- Index of the helper label in the runtime suffix. -/
def index : NumericHelper → Nat
  | .cast => 3
  | .f32 => 5
  | .f64 => 7

theorem label (op : NumericHelper) : runtimeStubs[op.index]? = some (.label op.symbol) := by
  cases op <;> rfl

theorem word (op : NumericHelper) : runtimeStubs[op.index+1]? = some boundaryWord := by
  cases op <;> rfl

theorem guarded (op : NumericHelper) (h : CodeLayout.Checked p) :
    op.Guarded h.runnerImage.program.toExecutable :=
  fun _ _ st => h.inactive op.label op.word st

/-- The runner's external step satisfies Kraken's call contract with no
extra stack. X30 returns control to the caller. Memory, SP and the
callee-saved registers are preserved for every choice of arguments. -/
theorem callSpec (op : NumericHelper) [Kraken.WellFormedLayout p]
    (guard : op.Guarded p.toExecutable)
    (entry : op.symbol ∈ Kraken.Program.labels p) (ra : Int64) (R : DataMem → Prop) :
    Kraken.CallSpec Mode.runner.step p op.symbol ra (Call 0 R ra)
      (helperResult op.eval (Ret 0 R ra)) entry := by
  intro d initial
  refine Eventually.step _ (Eq (op.resume d)) (Or.inr ⟨op, guard, ?_, rfl⟩) ?_
  · exact Option.eq_some_of_isSome (Kraken.label?_isSome_of_mem (p := p) entry)
  rintro _ rfl
  exact .done _ ⟨Int64.toBitVec_inj.mp initial.2.1,
    ⟨rfl, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, initial.2.2⟩, rfl⟩

end Preservation.NumericHelper

/-- All runtime obligations follow from the runner image itself, including
when a procedure uses casts or floating-point arithmetic. -/
theorem CodeLayout.Checked.runtime (h : CodeLayout.Checked p) :
    RuntimeLinked h.runnerImage 0 := by
  have helper (op : NumericHelper) : Preservation.helper h.runnerImage 0 op.symbol op.eval := by
    intro i _
    have entry : op.symbol ∈ Kraken.Program.labels h.runnerImage.program := by
      change op.symbol ∈ Kraken.Program.labels (p ++ runtimeStubs)
      rw [Kraken.Program.labels, List.filterMap_append]
      exact List.mem_append.mpr (.inr (by cases op <;> decide))
    exact ⟨entry, op.callSpec (op.guarded h) entry _⟩
  refine ⟨?_, helper .cast, helper .f32, helper .f64⟩
  intro _
  change "abort" ∈ Kraken.Program.labels (p ++ runtimeStubs)
  rw [Kraken.Program.labels, List.filterMap_append]
  exact List.mem_append.mpr (.inr (by decide))

namespace CodeLayout.Checked

open Preservation (ScalarHelper)

def extended (h : CodeLayout.Checked p) (op : ScalarHelper) : Image :=
  {h.runnerImage with mode := .extended op}

/-- The new entry consumes an otherwise non-executable word in the image.
It lies strictly before the standard runtime and cannot shadow any helper. -/
theorem guarded (h : CodeLayout.Checked p) (op : ScalarHelper) {i : Nat}
    (label : p[i]? = some (.label op.symbol)) (word : p[i+1]? = some boundaryWord) :
    op.Guarded (h.extended op).program.toExecutable := by
  obtain ⟨fits,_⟩ := List.getElem?_eq_some_iff.mp word
  have entry : h.runnerImage.program[i]? = some (.label op.symbol) := by
    change (p ++ runtimeStubs)[i]? = _
    rwa [List.getElem?_append_left (by omega)]
  have data : h.runnerImage.program[i+1]? = some boundaryWord := by
    change (p ++ runtimeStubs)[i+1]? = _
    rwa [List.getElem?_append_left fits]
  change op.Guarded h.runnerImage.program.toExecutable
  unfold ScalarHelper.Guarded
  rw [Image.resolve entry, ← label_pc entry]
  constructor
  · intro s P step eq
    exact cannot_step data step (Option.some.inj eq.symm)
  · intro other
    rw [h.boundary other.label]
    exact fun eq => word_before data (show i + 1 < p.length + (other.index + 1) by omega)
      (Option.some.inj eq)

/-- Standard helper calls still execute unchanged with a scalar extension. -/
theorem extended_runtime (h : CodeLayout.Checked p) (op : ScalarHelper) :
    RuntimeLinked (h.extended op) 0 := by
  have lift {s : MachineState} {P : MachineState → Prop}
      (run : Eventually h.runnerImage.step P s) :
      Eventually (h.extended op).step P s := by
    induction run with
    | done _ hit => exact .done _ hit
    | step t q step _ ih => exact .step t q (.inl step) ih
  have keep {symbol fn} (run : Preservation.helper h.runnerImage 0 symbol fn) :
      Preservation.helper (h.extended op) 0 symbol fn := by
    intro i found
    obtain ⟨entry, call⟩ := run i found
    refine ⟨entry, ?_⟩
    intro R d pre
    exact lift (call R d pre)
  exact ⟨h.runtime.abort,keep h.runtime.cast,keep h.runtime.f32,keep h.runtime.f64⟩

end CodeLayout.Checked

/-- The standalone theorem at the runner's addresses with no external
layout proof or runtime stack reservation. -/
theorem compileKernel_image_correct (kernel : Kernel ps r)
    (compiled : AArch64Cde.compileKernel name kernel = .ok fs) :
    let m := (AArch64Cde.compileKernel_layout compiled).runnerImage
    ∃ bytes, bytes ≤ 32784 ∧ bytes % 16 = 0 ∧ m.program[0]? = some (.label name) ∧
      RunsKernel (ps := ps) (k := r) m bytes 0 (Semantics.evalKernel kernel) := by
  have valid := AArch64Cde.compileKernel_layout compiled
  obtain ⟨bytes, bound, aligned, run⟩ := compileKernel_correct kernel compiled
  obtain ⟨label, invoke⟩ := run valid.runnerImage runtimeStubs rfl
  exact ⟨bytes, bound, aligned, label, invoke 0 valid.runtime⟩

/-- The same placement for a borrowed array, including its final contents. -/
theorem compileMutArray_image_correct {f : Function} (kernel : MutArrayKernel k r)
    (compiled : AArch64Cde.compileMutArray name kernel = .ok f) :
    let m := (AArch64Cde.compileMutArray_layout compiled).runnerImage
    ∃ bytes, bytes ≤ 32784 ∧ bytes % 16 = 0 ∧ m.program[0]? = some (.label name) ∧
      RunsMutArray k r m 0 bytes 0 (Semantics.runMutArray kernel) := by
  have valid := AArch64Cde.compileMutArray_layout compiled
  obtain ⟨bytes, bound, aligned, run⟩ := compileMutArray_correct kernel compiled
  obtain ⟨label, invoke⟩ := run valid.runnerImage 0 runtimeStubs (List.drop_zero ..)
  exact ⟨bytes, bound, aligned, label, invoke 0 valid.runtime⟩

/-- Every named procedure in the runner's image uses the semantic
definition associated with the same typed declaration. -/
theorem compileModule_image_correct {exports : List Prototype} (mod : KernelModule exports)
    {q : Prototype} (entry : Declared exports q) {α : Type} (select : References AArch64Cde.top exports → α)
    [CdeTop.CheckExport AArch64Cde.top α]
    (compiled : AArch64Cde.compileModule (mod.toModule AArch64Cde.top select) = .ok fs) :
    let m := (AArch64Cde.compileModule_layout compiled).runnerImage
    ∃ fn, ((Semantics.runModule (Exports := fun C => CdeTop.Ref C q.params q.result)
        (mod.exportProcedure entry)).map (fun ref => (ref.name, ref.symbol.value))) = .ok (q.name, fn) ∧
      ∃ need, need ≤ exports.length * 32784 ∧ need % 16 = 0 ∧
        ∀ bytes, need ≤ bytes → bytes ≤ 2^64 →
          Callee m bytes q.name q.params q.result (Semantics.applyInputs q.params fn) := by
  have valid := AArch64Cde.compileModule_layout compiled
  obtain ⟨fn, linked, need, bound, aligned, run⟩ := compileModule_correct mod entry select compiled
  refine ⟨fn, linked, need, bound, aligned, ?_⟩
  intro bytes room fit
  exact run valid.runnerImage [] runtimeStubs rfl 0 bytes valid.runtime room fit

end LeanGen.AArch64
