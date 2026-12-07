import LeanGen.LLVM.BodyCorrectness

set_option autoImplicit false
namespace LeanGen.LLVM.Preservation
open Lean.IR (FnBody VarId)
open Cde (Dim Scalar)

/-- The actual native compiler preserves every supported standalone kernel. At a
target-accepted invocation, source returns, bounds failures, and divergence agree with
execution of the compiled IR. Successful returns also restore the entire caller heap. -/
theorem kernel_correct {ps : List CdeTop.Param} {r : Scalar} (p : CdeTop.Kernel ps r) : KernelCorrect p := by
  intro name target ir xs
  dsimp only
  intro compiled accepted fits
  let input := Invocation.ofInputs ps xs {}
  let env : Dim.Env := fun i => (CdeTop.ProcArgs.sizes ps xs)[i]?.getD 0
  let owner := Lean.Name.mkSimple name
  let start : BuildState := ps.foldl parameterState {owner}
  obtain ⟨R,a,b,ret,t,slots,regs,allowed,deriv,source,built,single,prepared,checked,bindings,entered⟩ :=
    kernel_body_entry xs target compiled accepted fits
  have ctx : OpenContext R := {
    registers := by
      intro σ ty x y h
      cases allowed.exp h <;> exact ⟨_,rfl⟩
    live := by
      intro σ ty x y h
      cases allowed.exp h <;> infer_instance
    closed := fun h => allowed.symbol h }
  have stmt := statement_preserved ctx deriv
  have actual := LLVMCde.statement_of_result built
  have state := stmt.state _ _ _ actual
  let f := Build.finish owner (.scalar r) ret t
  let k := FnBody.ret (.var ret)
  let frame : Eval.Frame := ⟨f,t.instructions k,regs,Array.replicate t.nextJoin none,input.memory.size⟩
  let M : Machine := ⟨target.width,ir,[],shape frame,slots,input.memory,prepared.order⟩
  let memory := input.memory ++ (slots.map StackSlot.block).toArray
  obtain ⟨owns, allocations, instructions, _⟩ := parameter_prefix ps ({owner} : BuildState)
  obtain ⟨code, emitted⟩ := state.code
  have sameCode : t.instructions = codePrefix code := by rw [emitted,instructions]; rfl
  let c : Span start t := {
    code, slots, state, instructions := emitted
    allocations := by rw [allocations,owns]; exact prepared.prologue
    range := by
      intro slot h
      obtain ⟨i,hi,atSlot⟩ := List.getElem_of_mem h
      subst slot
      obtain ⟨lo,bound,op,_,_⟩ := prepared.entry i hi
      exact ⟨lo,bound,op⟩ }
  have inside : Installed M c := by
    refine ⟨owns.symm, Nat.le_of_eq prepared.registers.symm, by simp [M,shape,frame], fun h => h, ?_,
      fun _ h => h, fun _ h _ _ => h⟩
    change ∀ x ∈ code, instructionFits target.width f x
    exact ((widths_prefix_iff ..).mp (sameCode ▸ checked)).1
  have initial : Based start := ⟨⟨[], instructions⟩, ⟨[], allocations⟩⟩
  have resident : Resident M regs memory := by
    refine ⟨CallerPrefix.append ..,fun i hi => (prepared.entry i hi).2.2.2.2,?_⟩
    intro i hi
    refine ⟨slots[i].block, ?_, rfl, by simp [M,StackSlot.block], rfl, ?_⟩
    · change (input.memory ++ (slots.map StackSlot.block).toArray)[input.memory.size+i]? = _
      have hi' : i < slots.length := hi
      simp [Array.getElem?_append_right, List.getElem?_eq_getElem hi']
    · simpa [StackSlot.block] using (prepared.entry i hi).2.2.2.1
  let place : Nat → Nat := fun _ => 0
  have entry : Environment R 0 place (σ := .closed) () M start regs memory := by
    refine { bindings := bindings _
             dims := ?_
             represented := trivial
             live := trivial
             distinct := fun _ _ hi => (Nat.not_lt_zero _ hi).elim
             depth_le := Nat.le_refl _
             active := fun _ hi => (Nat.not_lt_zero _ hi).elim }
    intro i v hv
    obtain ⟨arg,width⟩ := parameter_dimension xs owner target.width fits i v hv
    refine ⟨?_,prepared.inputs.lookup arg,width⟩
    exact (parameter_layout xs owner target.width fits).next ▸ (Array.getElem?_eq_some_iff.mp arg).1
  have simulated := ((stmt.runs place ()).execute actual initial c M inside frame memory k rfl resident entry)
  have started : (⟨{frame with body := codePrefix c.code k},memory⟩ : Configuration) = ⟨frame,memory⟩ := by
    change (⟨{frame with body := codePrefix code k},memory⟩ : Configuration) = _
    rw [← sameCode]
  rw [started] at simulated
  refine ⟨_,runKernel_of_compileKernel compiled,?_⟩
  rw [Semantics.applyInputs_kernelFunction,source]
  cases result : a () with
  | ok pair =>
    obtain ⟨x,unused⟩ := pair
    change Agrees r ((a ()).map Prod.fst) ir owner input target.width
    rw [result]
    rw [result] at simulated
    obtain ⟨cost,out,_,step,pc,scope,live,_,_,raw,lookup,rep⟩ := simulated
    have decoded := rep place (fun _ _ => rfl)
    change raw.decodeScalar r = some x at decoded
    have base := congrArg FrameShape.base scope.layout
    change out.frame.base = input.memory.size at base
    have finish : out.run M.width M.program [] 1 = .ok (raw,input.memory) := by
      have retStep := Eval.run_return (w := M.width) (p := M.program) (f := out.frame) out.memory 0 lookup
      change out.frame.body = FnBody.ret (.var ret) at pc
      rw [← pc] at retStep
      change out.run M.width M.program [] 1 = .ok (raw,out.memory.shrink out.frame.base) at retStep
      apply retStep.trans
      rw [base]
      exact congrArg (fun mem => Except.ok (raw,mem)) live.caller.shrink
    exact ⟨(1+cost)+slots.length,raw,(entered _).trans ((step 1).trans finish),decoded⟩
  | error fault =>
    change Agrees r ((a ()).map Prod.fst) ir owner input target.width
    rw [result]
    rw [result] at simulated
    cases fault with
    | invalidProcedure | timeout => exact simulated
    | outOfBounds =>
      obtain ⟨n,aborted⟩ := simulated
      exact ⟨n+slots.length, (entered n).trans aborted⟩
    | diverged =>
      intro fuel
      have longer := (entered fuel).trans (simulated fuel)
      apply Classical.byContradiction
      intro finished
      have same := Eval.execute_add_fuel (p := ir) (name := owner) (args := input.args) (m := input.memory)
        (w := target.width) (fuel := fuel) rfl finished slots.length
      rw [Nat.add_comm slots.length fuel, longer] at same
      exact finished same.symm

end LeanGen.LLVM.Preservation
