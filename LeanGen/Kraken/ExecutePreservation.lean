import LeanGen.Kraken.Execution

/-! Agreement of the actual fuel-bounded evaluator with the source
semantics, for standalone kernels, borrowed arrays and named procedures. -/

set_option autoImplicit false
namespace LeanGen.AArch64
open CdeTop (Param Kernel ProcArgs MutArrayKernel Declared Prototype References KernelModule)
open Kraken.AArch64.AAPCS64 Kraken.AArch64.Stack Std.ExtHashMap
open Preservation (Actual actuals Passed caller Conforms arg link_register packed representsArray)

variable {name : String} {ps : List Param} {k r : Cde.Scalar} {fs : Module}
    {f : Function} {data : MachineData} {bytes : Nat} {P : DataMem → Prop}

namespace Runner

/-- The caller provides an aligned stack and a separate memory region.
The runner itself sets X30, so its initial value is unrestricted. -/
def Ready (bytes : Nat) (P : DataMem → Prop) (data : MachineData) : Prop :=
  EntryAligned data ∧ (data.dmem =⋆ Reserve bytes data.regs.SP.toBitVec ⋆ P)

/-- Return preserves SP, the callee-saved registers and all memory described
by P. The reserved stack may contain scratch data. -/
def Restores (bytes : Nat) (P : DataMem → Prop) (data final : MachineData) : Prop :=
  final.regs.SP.toBitVec = data.regs.SP.toBitVec ∧ SavedRegs data final ∧
    (final.dmem =⋆ Reserve bytes data.regs.SP.toBitVec ⋆ P)

theorem Ready.enter (h : Ready bytes P data) (ra : Int64) :
    Call bytes P ra (Runner.enter data ra) :=
  ⟨h.1, Int64.toBitVec_toUInt64 ra, h.2⟩

private theorem pass_args (ra : Int64) (args : List Actual) (i : Nat)
    (h : Passed data.regs i args) : Passed (enter data ra).regs i args := by
  induction args generalizing i with
  | nil => trivial
  | cons a args ih =>
    cases a <;> simp only [Passed, enter, link_register] at h ⊢
    · exact ⟨h.1, ih _ h.2⟩
    · exact ⟨h.1, h.2.1, h.2.2.1, ih _ h.2.2.2⟩

private theorem unchanged (ra : Int64) (rest : DataMem) (args : List Actual) (i : Nat) :
    caller (enter data ra).regs rest i args = caller data.regs rest i args := by
  induction args generalizing i with
  | nil => rfl
  | cons a args ih =>
    cases a <;> simp only [caller, ih]
    simp only [enter, link_register]

private theorem no_extra (ra : Int64) (rest : DataMem) (args : List Actual) :
    Preservation.outside (enter data ra) bytes 0 rest args = caller data.regs rest 0 args := by
  simp only [Preservation.outside, Reserve, Owned.zero, emp_sep, unchanged]

private theorem conforms (ra : Int64) (args : List Actual) (i : Nat)
    (h : Conforms data.regs P i args) : Conforms (enter data ra).regs P i args := by
  induction args generalizing i with
  | nil => trivial
  | cons a args ih =>
    cases a <;> simp only [Conforms, enter, link_register] at h ⊢
    · exact ⟨h.1, ih _ h.2⟩
    · exact ⟨h.1, h.2.1, ih _ h.2.2⟩

end Runner

private theorem kernel_exported {p : Kernel ps r}
    (compiled : KrakenCde.compileKernel name p = .ok fs) :
    fs.any (·.name == name) = true := by
  cases selected : leaf? ⟨name, ps, r, (p KrakenCde.top).describe {}⟩ with
  | some g =>
    have eq := KrakenCde.compileKernel_of_leaf (p := p)
      (KrakenCde.validate_of_compileKernel compiled) selected
    have named := (Leaf.selected_code selected).2.2.1
    rw [Except.ok.inj (compiled.symm.trans eq)]
    exact Array.any_eq_true'.mpr ⟨g, by simp, beq_iff_eq.mpr named⟩
  | none =>
    obtain ⟨g, built, rfl⟩ := KrakenCde.function_of_compileKernel compiled selected
    obtain ⟨_, _, _, _, _, rfl⟩ := Build.function_ok built
    exact Array.any_eq_true.mpr ⟨0, by simp, beq_iff_eq.mpr rfl⟩

private theorem mutable_exported {p : MutArrayKernel k r}
    (compiled : KrakenCde.compileMutArray name p = .ok f) :
    #[f].any (·.name == name) = true := by
  obtain ⟨_, _, _, _, _, rfl⟩ := Preservation.Writable.extract compiled
  exact Array.any_eq_true.mpr ⟨0, by simp, beq_iff_eq.mpr rfl⟩

/-- Standalone compiler correctness for every input and fuel budget.
Only the caller's stack and arguments have to be supplied. -/
theorem compileKernel_execute_correct (p : Kernel ps r)
    (compiled : KrakenCde.compileKernel name p = .ok fs)
    (closed : NoNumericCalls fs.program) :
    ∃ bytes, bytes ≤ 32784 ∧ bytes % 16 = 0 ∧
    ∀ (xs : ProcArgs ps) (d : MachineData) (rest : DataMem),
      let inputs := actuals ps xs
      let saved := caller d.regs rest 0 inputs
      Passed d.regs 0 inputs → Runner.Ready bytes saved d →
      ExecutionAgrees (fs.execute name d) (Semantics.evalKernel p xs) (fun x final =>
        Runner.Restores bytes saved d final ∧ Runtime.decode r final.regs.X0 = x) := by
  obtain ⟨n, bound, aligned, label, run⟩ := compileKernel_image_correct p compiled closed
  refine ⟨n, bound, aligned, ?_⟩
  intro xs d rest inputs saved passed ready
  have check := KrakenCde.compileModule_check compiled
  apply Module.execute_correct check (kernel_exported compiled) label
  let ra := (KrakenCde.compileKernel_layout compiled).driver.stop
  have invoke := run xs (Runner.enter d ra) ra rest (Runner.pass_args ra inputs 0 passed)
  rw [Runner.no_extra] at invoke
  exact invoke (ready.enter ra)

private theorem execute_single {i : Nat} {α : Type}
    {src : Except Semantics.Fault α} {post : α → MachineData → Prop}
    (checked : Module.check #[f] = .ok ()) (exported : #[f].any (·.name == name) = true)
    (valid : CodeLayout.Checked f.code)
    (label : valid.runnerImage.program[i]? = some (.label name))
    (seen : Preservation.Observes valid.runnerImage src
      (fun x t => t.pc = valid.driver.stop ∧ post x t.data)
      (valid.runnerImage.atPC i (Runner.enter data valid.driver.stop))) :
    ExecutionAgrees (Module.execute #[f] name data) src post := by
  have eq : Module.program #[f] = f.code := by simp [Module.program]
  generalize f.code = code at eq valid label seen
  subst code
  exact Module.execute_correct checked exported label seen

/-- On success, the actual returned memory contains the final array at the
original address, with the remaining caller memory unchanged. -/
theorem compileMutArray_execute_correct (p : MutArrayKernel k r)
    (compiled : KrakenCde.compileMutArray name p = .ok f)
    (closed : NoNumericCalls f.code) :
    ∃ bytes, bytes ≤ 32784 ∧ bytes % 16 = 0 ∧
    ∀ (xs : Array k.denote) (d : MachineData) (rest : DataMem),
      let addr := d.regs.X1.toBitVec
      d.regs.X0.toNat = xs.size → xs.size * (k.width/8) ≤ 2^64 →
      Runner.Ready bytes (Eq ((packed k xs).At addr) ⋆ Eq rest) d →
      ExecutionAgrees (Module.execute #[f] name d) (Semantics.runMutArray p xs) (fun y final =>
        ∃ bs : List UInt8, bs.length = xs.size * (k.width/8) ∧ representsArray k y.2 bs ∧
          Runner.Restores bytes (Eq (bs.At addr) ⋆ Eq rest) d final ∧
          Runtime.decode r final.regs.X0 = y.1) := by
  obtain ⟨n, bound, aligned, label, run⟩ := compileMutArray_image_correct p compiled closed
  refine ⟨n, bound, aligned, ?_⟩
  intro xs d rest addr len fit ready
  have valid := KrakenCde.compileMutArray_layout compiled
  apply execute_single (KrakenCde.compileMutArray_check compiled) (mutable_exported compiled) valid label
  let ra := valid.driver.stop
  have invoke := run xs (Runner.enter d ra) ra rest len fit
  rw [Runner.no_extra] at invoke
  refine (invoke (ready.enter ra)).weaken ?_
  rintro y t ⟨bs, size, array, pc, ret, value⟩
  exact ⟨pc, bs, size, array, ret, value⟩

/-- The selected entry of a linked module agrees with the function retrieved
from the semantic linker, for all conforming calls and all fuel budgets. -/
theorem compileModule_execute_correct {exports : List Prototype} (mod : KernelModule exports)
    {q : Prototype} (entry : Declared exports q) {α : Type}
    (select : References KrakenCde.top exports → α) [CdeTop.CheckExport KrakenCde.top α]
    (compiled : KrakenCde.compileModule (mod.toModule KrakenCde.top select) = .ok fs)
    (closed : NoNumericCalls fs.program) :
    ∃ fn, ((Semantics.runModule (Exports := fun C => CdeTop.Ref C q.params q.result)
        (mod.exportProcedure entry)).map (fun ref => (ref.name, ref.symbol.value))) = .ok (q.name, fn) ∧
      ∃ need, need ≤ exports.length * 32784 ∧ need % 16 = 0 ∧
        ∀ bytes, need ≤ bytes → bytes ≤ 2^64 →
        ∀ (xs : ProcArgs q.params) (d : MachineData) (P : DataMem → Prop),
          Conforms d.regs P 0 (actuals q.params xs) → Runner.Ready bytes P d →
          ExecutionAgrees (fs.execute q.name d) (Semantics.applyInputs q.params fn xs)
            (fun x final => Runner.Restores bytes P d final ∧
              Preservation.Admissible (.scalar q.result) final.regs.X0 ∧
              Runtime.decode q.result final.regs.X0 = x) := by
  obtain ⟨fn, linked, need, bound, aligned, run⟩ :=
    compileModule_image_correct mod entry select compiled closed
  refine ⟨fn, linked, need, bound, aligned, ?_⟩
  intro bytes room fit xs d P args ready
  obtain ⟨i, label, invoke⟩ := run bytes room fit
  have exported := compileModule_exported mod entry select compiled
  apply Module.execute_correct (KrakenCde.compileModule_check compiled) exported label
  let ra := (KrakenCde.compileModule_layout compiled).driver.stop
  exact invoke xs (Runner.enter d ra) ra P (Runner.conforms ra _ _ args) (ready.enter ra)

end LeanGen.AArch64
