import LeanGen.LLVM.ProcedureEntry

/-! Execution of a compiled procedure inside a module of previously verified callees. -/

set_option autoImplicit false
namespace LeanGen.LLVM.Preservation
open Lean.IR (FnBody VarId)
open Cde (Dim Scalar)
open CdeTop.Operations (Derives)

/-- Every body constructed from the supported operations implements its source meaning
at a call site. The incoming ABI operands may point anywhere in the caller's live heap. -/
theorem procedure_execution {ps : List CdeTop.Param} {r : Scalar} {target : Target} {ir : Program}
    {mem : Eval.Memory} (xs : Actuals target.width mem ps) {env : Dim.Env}
    (sizes : ∀ i, env i = (xs.sizes #[])[i]?.getD 0)
    {R : BodyRelation env} {a : (Semantics.kernelOperations env).Proc ps r}
    {b : LLVMCde.kernelOperations.Proc ps r} (derived : Derives R (.proc ps r) a b)
    (closed : ∀ {σ t x y}, R.exp σ t x y → False)
    (symbols : ∀ {qs k f g}, R.symbol qs k f g → Callee target.width ir qs k f (LLVMCde.symbolFunction g))
    {name : String} {fn : Function}
    (compiled : Build.function name (.scalar r) (LLVMCde.procedureAction b) = .ok fn)
    (member : fn ∈ ir) (accepted : (ir.toLLVM target).isOk = true) :
    ProcedureExecution target.width ir fn (xs.raw #[]) mem r (xs.apply (a 0)) := by
  let owner := Lean.Name.mkSimple name
  let start : BuildState := ps.foldl parameterState {owner}
  have empty : Formals ir target.width mem ({owner} : BuildState) #[] R := {
    layout := ⟨rfl,rfl,rfl,by simp⟩
    context := ⟨fun h => (closed h).elim,fun h => (closed h).elim⟩
    symbols := symbols
    bindings := fun _ _ _ _ _ _ _ _ _ h => (closed h).elim
    dimensions := by simp }
  obtain ⟨S,src,dst,formals,body,meaning,lowered⟩ := open_procedure xs empty #[] rfl sizes derived
  unfold Build.function at compiled
  obtain ⟨⟨ret,t⟩,built,same⟩ := CdeTop.exists_of_bind_eq_ok compiled
  cases same
  let f := Build.finish owner (.scalar r) ret t
  let k := FnBody.ret (.var ret)
  let code := t.instructions k
  have actual := LLVMCde.statement_of_result (lowered.symm.trans built)
  have stmt := statement_preserved formals.context body
  have state := stmt.state _ _ _ actual
  have layout : ParameterLayout target.width start (xs.raw #[]) := formals.layout
  have nr := layout.next
  have roomArgs : (xs.raw #[]).size ≤ t.nextVar := nr ▸ state.vars
  have numbered (i : Nat) (hi : i < t.params.size) : t.params[i].x.idx = i := by
    simpa [state.params] using layout.numbered i (by rwa [← state.params])
  obtain ⟨regs,room,read,enter⟩ := Eval.enter_parameters (f := f)
    (show f.decl = .fdecl owner t.params (.scalar r : NativeType).ir _ _ from rfl)
    ((congrArg Array.size state.params).trans layout.params) numbered roomArgs mem.size
  let first := entryFrame owner r ret t regs mem.size
  refine ⟨?_,first,enter,?_⟩
  · change (t.paramTypes.zip (xs.raw #[])).all _ = true
    rw [state.types]
    exact layout.valid
  intro stack
  obtain ⟨slots,allocations,order,ids⟩ := state.reserved
  obtain ⟨owns, allocs, instr, _⟩ := parameter_prefix ps ({owner} : BuildState)
  have prologue : t.allocations = allocationCode owner slots := by rw [allocations, owns, allocs]; rfl
  have ops (slot : StackSlot) (h : slot ∈ slots) : f.primitives[slot.operator]? = some (.alloc slot.element slot.count) :=
    (ids slot h).2.2
  have checked : WidthsChecked target.width f (t.allocations code) := WidthsChecked.of_member
    (name := owner) (by rfl) member accepted
  rw [prologue] at checked
  obtain ⟨fits,widths⟩ := widths_allocationCode slots code ops checked
  let afterRegs := reservedRegisters regs mem.size slots
  let frame : Eval.Frame := ⟨f,code,afterRegs,Array.replicate t.nextJoin none,mem.size⟩
  let M : Machine := ⟨target.width,ir,stack,shape frame,slots,mem,order⟩
  let memory := mem ++ (slots.map StackSlot.block).toArray
  have roomSlot (slot : StackSlot) (h : slot ∈ slots) : slot.var.idx < regs.size := room ▸ (ids slot h).2.1
  have registers : RegistersMatch (xs.raw #[]) afterRegs := by
    intro i hi
    rw [show afterRegs[i]? = regs[i]? from reservedRegisters_other _ _ _ _
      (fun slot h => Nat.ne_of_lt (Nat.lt_of_lt_of_le hi (nr ▸ (ids slot h).1)))]
    exact read i hi
  have prologueSteps : Steps target.width ir stack ⟨first,mem⟩ ⟨frame,memory⟩ slots.length := by
    intro fuel
    change Eval.run _ _ _ {first with body := t.allocations code} stack mem = _
    rw [prologue]
    exact run_allocationCode target.width ir slots first stack mem code fuel roomSlot ops fits
  obtain ⟨seq,emitted⟩ := state.code
  have exactCode : t.instructions = codePrefix seq := by rw [emitted,instr]; rfl
  let span : Span start t := ⟨seq, slots, state, emitted, allocations, ids⟩
  have installed : Installed M span := by
    refine ⟨owns.symm,?_,by simp [M,shape,frame], fun h => h, ?_,fun _ h => h,fun _ h _ _ => h⟩
    · change t.nextVar ≤ afterRegs.size
      simp [afterRegs,reservedRegisters_size,room]
    · change WidthsChecked target.width f (t.instructions k) at widths
      exact ((widths_prefix_iff ..).mp (exactCode ▸ widths)).1
  have based : Based start := ⟨⟨[], instr⟩,⟨[],allocs⟩⟩
  have resident : Resident M afterRegs memory := by
    refine ⟨CallerPrefix.append ..,fun i hi => reservedRegisters_slot slots regs mem.size order roomSlot i hi,?_⟩
    intro i hi
    refine ⟨slots[i].block, ?_,rfl,by simp [M,StackSlot.block],rfl,?_⟩
    · change (mem ++ (slots.map StackSlot.block).toArray)[mem.size+i]? = _
      have hi' : i < slots.length := hi
      simp [Array.getElem?_append_right,List.getElem?_eq_getElem hi']
    · simpa [StackSlot.block] using fits _ (List.getElem_mem hi)
  let place : Nat → Nat := fun _ => 0
  have initial : Environment S 0 place (σ := .closed) () M start afterRegs memory := by
    refine { bindings := formals.bindings afterRegs registers _ (Nat.le_refl _) place
             symbols := formals.symbols
             dims := ?_
             represented := trivial
             live := trivial
             distinct := fun _ _ hi => (Nat.not_lt_zero _ hi).elim
             depth_le := Nat.le_refl _
             active := fun _ hi => (Nat.not_lt_zero _ hi).elim }
    intro i v hv
    obtain ⟨arg,width⟩ := formals.dimensions i v hv
    exact ⟨nr ▸ (Array.getElem?_eq_some_iff.mp arg).1,registers.lookup arg,width⟩
  have simulated := (stmt.runs place ()).execute actual based span M installed frame memory k rfl resident initial
  have started : (⟨{frame with body := codePrefix span.code k},memory⟩ : Configuration) = ⟨frame,memory⟩ := by
    change (⟨{frame with body := codePrefix seq k},memory⟩ : Configuration) = _
    rw [← exactCode]
  rw [started] at simulated
  apply prologueSteps.prepend (floor := 0) _ (Nat.zero_le _)
  change xs.apply (a 0) = _ at meaning
  rw [meaning]
  change RunsTo _ _ _ _ ((src ()).map Prod.fst) _
  cases result : src () with
  | ok pair =>
    obtain ⟨x,unused⟩ := pair
    rw [result] at simulated
    obtain ⟨cost,out,lo,steps,pc,scope,live,_,_,raw,lookup,rep⟩ := simulated
    refine ⟨cost,out,lo,steps,.var ret,raw,pc,lookup,rep place (fun _ _ => rfl),?_⟩
    have base : out.frame.base = mem.size := congrArg FrameShape.base scope.layout
    rw [base]
    exact live.caller.shrink
  | error fault =>
    rw [result] at simulated
    cases fault <;> exact simulated

end LeanGen.LLVM.Preservation
