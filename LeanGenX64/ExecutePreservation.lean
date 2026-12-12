import LeanGenX64.Execution
import LeanGenX64.KernelPreservation
import LeanGenX64.ModulePreservation
import LeanGenX64.MutArrayPreservation

/-! Agreement with the executable System V runner. The caller supplies the
arguments and stack, including the return address. The checked program and
the runner supply all the runtime contracts. -/

set_option autoImplicit false
namespace LeanGen.X64
open CdeTop (Param Kernel ProcArgs MutArrayKernel Declared Prototype References KernelModule)
open Kraken.X64.SysV Std.ExtHashMap
open Preservation

variable {name : String} {ps : List Param} {k r : Cde.Scalar} {program : Program}

/-- The total stack budget includes the return address and any stack arguments.
The extra word allows a call to one of the arithmetic helpers. -/
def Executes (h : CodeLayout.Checked program) (need : Nat) (name : String)
    (ps : List Param) (r : Cde.Scalar) (source : ProcArgs ps → Except Semantics.Fault r.denote) : Prop :=
  ∀ total : Nat, need + 8 ≤ total → total ≤ 2^64 →
  ∀ (xs : ProcArgs ps) (d : MachineData) (x y : UInt64) (P : DataMem → Prop),
    let n := arity ps
    let frame := Frame.Arguments n d x y P
    Conforms (given n d x y) P 0 (actuals ps xs) →
    Kraken.X64.SysV.Call (total-callBytes n) frame h.driver.stop d →
    ExecutionAgrees (executeProgram program name d) (source xs) (fun v out =>
      Ret (total-callBytes n) frame h.driver.stop d out ∧ Admissible (.scalar r) out.regs.rax ∧
        Runtime.decode r out.regs.rax = v)

private theorem executes_of_agrees {need : Nat}
    {source : ProcArgs ps → Except Semantics.Fault r.denote}
    (h : CodeLayout.Checked program) (proof : ModuleAgrees program need name ps r source) :
    Executes h need name ps r source := by
  intro total budget fit xs d x y P n frame inputs call
  obtain ⟨i, label, _, run⟩ := proof h.runnerImage [] boundaries rfl 8 total h.runtime budget fit
  exact executeProgram_correct h label (run xs d x y _ P inputs call)

/-- Every successfully compiled standalone kernel, for all inputs and fuel budgets. -/
theorem compileKernel_execute_correct (p : Kernel ps r)
    (compiled : X64Cde.kernelProgram name p = .ok program) :
    ∃ need, need ≤ 32832 ∧ need % 16 = 0 ∧
      Executes (X64Cde.kernelProgram_layout compiled) need name ps r (Semantics.evalKernel p) := by
  obtain ⟨need, bound, aligned, proof⟩ := compileKernel_correct p compiled
  exact ⟨need, bound, aligned, executes_of_agrees _ proof⟩

/-- Executing a declared entry, including calls to earlier definitions,
agrees with the function provided by the semantic linker. -/
theorem compileModule_execute_correct {exports : List Prototype} (m : KernelModule exports)
    {p : Prototype} (entry : Declared exports p) {α : Type} (select : References X64Cde.top exports → α)
    [CdeTop.CheckExport X64Cde.top α]
    (compiled : X64Cde.compileProgram (m.toModule X64Cde.top select) = .ok program) :
    ∃ fn, ((Semantics.runModule (Exports := fun C => CdeTop.Ref C p.params p.result)
        (m.exportProcedure entry)).map (fun ref => (ref.name, ref.symbol.value))) = .ok (p.name,fn) ∧
      ∃ need, need ≤ exports.length * 32832 ∧ need % 16 = 0 ∧
        Executes (X64Cde.compileProgram_layout compiled) need p.name p.params p.result
          (Semantics.applyInputs p.params fn) := by
  obtain ⟨fn, linked, need, bound, aligned, proof⟩ := compileModule_correct m entry select compiled
  exact ⟨fn, linked, need, bound, aligned, executes_of_agrees _ proof⟩

/-- The returned machine state contains both the result and the final
contents of the borrowed buffer at its original address. -/
theorem compileMutArray_execute_correct (p : MutArrayKernel k r)
    (compiled : X64Cde.mutArrayProgram name p = .ok program) :
    let ra := (X64Cde.mutArrayProgram_layout compiled).driver.stop
    ∃ need : Nat, need ≤ 32816 ∧ need % 16 = 0 ∧
    ∀ total : Nat, need + 8 ≤ total → total ≤ 2^64 →
    ∀ (xs : Array k.denote) (d : MachineData) (rest : DataMem → Prop),
      let addr := d.regs.rsi.toBitVec
      d.regs.rdi.toNat = xs.size → xs.size * (k.width/8) ≤ 2^64 →
      Kraken.X64.SysV.Call (total-8) (Eq ((packed k xs).At addr) ⋆ rest) ra d →
      ExecutionAgrees (executeProgram program name d) (Semantics.runMutArray p xs) (fun y out =>
        ∃ bs : List UInt8, bs.length = xs.size * (k.width/8) ∧ representsArray k y.2 bs ∧
          Ret (total-8) (Eq (bs.At addr) ⋆ rest) ra d out ∧ Runtime.decode r out.regs.rax = y.1) := by
  let h := X64Cde.mutArrayProgram_layout compiled
  obtain ⟨need, bound, aligned, proof⟩ := compileMutArray_correct p compiled
  obtain ⟨label, run⟩ := proof h.runnerImage 0 boundaries rfl
  refine ⟨need, bound, aligned, ?_⟩
  intro total budget fit xs d rest addr len fits call
  apply executeProgram_correct h label
  refine (run 8 total h.runtime budget fit xs d h.driver.stop rest len fits call).weaken ?_
  rintro y t ⟨bs, size, array, pc, ret, value⟩
  exact ⟨pc, bs, size, array, ret, value⟩

end LeanGen.X64
