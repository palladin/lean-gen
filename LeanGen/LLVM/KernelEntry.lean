import LeanGen.LLVM.Bindings

set_option autoImplicit false
namespace LeanGen.LLVM.Preservation

/-- The state the IR machine enters for the native builder's final declaration. -/
def entryFrame (owner : Lean.Name) (r : Cde.Scalar) (ret : Lean.IR.VarId) (s : BuildState)
    (regs : Eval.Registers) (base : Nat) : Eval.Frame :=
  ⟨Build.finish owner (.scalar r) ret s, s.allocations (s.instructions (.ret (.var ret))), regs,
    Array.replicate s.nextJoin none, base⟩

/-- For every compiled kernel, opening all the source binders and entering its actual IR
declaration give paired statements with every free source operand represented in the machine.
The IR body still includes the hoisted allocations, and execution starts at its first instruction. -/
theorem kernel_entry {ps : List CdeTop.Param} {r : Cde.Scalar} {p : CdeTop.Kernel ps r} {ir : Program} {name : String}
    (xs : CdeTop.ProcArgs ps) (w : SizeWidth) (compiled : LLVMCde.compileKernel name p = .ok ir)
    (fits : (Invocation.ofInputs ps xs {}).Fits w) :
    let input := Invocation.ofInputs ps xs {}
    let env : Cde.Dim.Env := fun i => (CdeTop.ProcArgs.sizes ps xs)[i]?.getD 0
    let owner := Lean.Name.mkSimple name
    let start := ps.foldl parameterState {owner}
    ∃ (R : CdeTop.Operations.Relation (Semantics.kernelOperations env) LLVMCde.kernelOperations), ∃ a b ret final, ∃ regs : Eval.Registers,
      R.Assumptions (arguments env input) ∧ CdeTop.Operations.Derives R (.stm .closed (.scalar r)) a b ∧
      Semantics.evalKernel p xs = Semantics.executeWith env a ∧
      (LLVMCde.resultAction b).run start = .ok (ret, final) ∧ ir = #[Build.finish owner (.scalar r) ret final] ∧
      BodyState start final ∧ regs.size = final.nextVar ∧ RegistersMatch input.args regs ∧ (∀ slots, Bindings R w input.memory 0 slots input.args.size regs) ∧
      ∀ fuel, Eval.execute ir owner input.args fuel input.memory w =
        Eval.run w ir fuel (entryFrame owner r ret final regs input.memory.size) [] input.memory := by
  let input := Invocation.ofInputs ps xs {}
  let env : Cde.Dim.Env := fun i => (CdeTop.ProcArgs.sizes ps xs)[i]?.getD 0
  let owner := Lean.Name.mkSimple name
  let start : BuildState := ps.foldl parameterState {owner}
  obtain ⟨ret, final, built, same⟩ := LLVMCde.state_of_compileKernel compiled
  obtain ⟨R, a, b, allowed, derivation, evaluated, lowered⟩ := (kernel_open_body p xs owner).opened
  have run : (LLVMCde.resultAction b).run start = .ok (ret, final) := lowered.symm.trans built
  have stable := LLVMCde.state_of_statement (fun _ _ _ => .error .outOfBounds) derivation
    (fun h => by cases allowed.exp h <;> exact Build.BodyAction.pure _) (fun h => allowed.symbol h)
  have kept := stable _ _ _ run
  have layout : ParameterLayout w start input.args := parameter_layout xs owner w fits
  let f := Build.finish owner (.scalar r) ret final
  have found : ir.find? (·.decl.name == owner) = some f := by
    rw [same]
    have named : f.decl.name = owner := rfl
    change #[f].find? _ = some f
    simp [named]
  have regsFit : input.args.size ≤ final.nextVar := layout.next ▸ kept.vars
  have numbered (i : Nat) (hi : i < final.params.size) : final.params[i].x.idx = i := by
    simpa [kept.params] using layout.numbered i (by rwa [← kept.params])
  obtain ⟨regs, room, allArgs, entered⟩ := Eval.execute_parameters (f := f) (w := w) found
    (show f.decl = .fdecl owner final.params (NativeType.scalar r).ir _ _ from rfl)
    ((congrArg Array.size kept.params).trans layout.params) numbered regsFit
    (by change (final.paramTypes.zip input.args).all _ = true; rw [kept.types]; exact layout.valid) input.memory
  exact ⟨R, a, b, ret, final, regs, allowed, derivation, evaluated, run, same, kept, room, allArgs,
    fun _ => Bindings.ofArguments fits allArgs allowed, entered⟩

theorem parameter_prefix (ps : List CdeTop.Param) (s : BuildState) :
    (ps.foldl parameterState s).owner = s.owner ∧
    (ps.foldl parameterState s).allocations = s.allocations ∧
    (ps.foldl parameterState s).instructions = s.instructions ∧
    (ps.foldl parameterState s).primitives = s.primitives := by
  induction ps generalizing s with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons p ps ih => cases p <;> exact ih _

/-- Target acceptance supplies each hoisted allocation's byte bound and also checks the
remaining body. The primitive table is the actual table used at run time. -/
theorem widths_allocationCode {w : SizeWidth} {f : Function} (slots : List StackSlot) (k : Lean.IR.FnBody)
    (entries : ∀ s ∈ slots, f.primitives[s.operator]? = some (.alloc s.element s.count))
    (checked : WidthsChecked w f (allocationCode f.decl.name slots k)) :
    (∀ s ∈ slots, s.element.allocationFits w s.count = true) ∧ WidthsChecked w f k := by
  induction slots with
  | nil => exact ⟨by simp, checked⟩
  | cons s ss ih =>
    cases checked with
    | vdecl valid next =>
      obtain ⟨rest, tail⟩ := ih (fun x hx => entries x (List.mem_cons_of_mem _ hx)) next
      refine ⟨?_, tail⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | inTail
      · exact valid _ _ _ (by simp [primIndex?, primName]) (entries _ (List.mem_cons_self ..))
      · exact rest x inTail

/-- At the first instruction after the prologue, every hoisted lexical cell has distinct,
writable storage and its address is in its assigned register. -/
structure Prepared (w : SizeWidth) (input : Invocation) (start final : BuildState) (f : Function)
    (slots : List StackSlot) (regs : Eval.Registers) : Prop where
  prologue : final.allocations = allocationCode f.decl.name slots
  registers : regs.size = final.nextVar
  inputs : RegistersMatch input.args regs
  order : slots.Pairwise (fun a b => a.var.idx < b.var.idx)
  entry (i : Nat) (hi : i < slots.length) :
    let slot := slots[i]
    start.nextVar ≤ slot.var.idx ∧ slot.var.idx < final.nextVar ∧
      f.primitives[slot.operator]? = some (.alloc slot.element slot.count) ∧
      slot.element.allocationFits w slot.count = true ∧
      regs[slot.var.idx]? = some (some (.ptr (input.memory.size+i) 0))

/-- The state after argument binding and all entry allocations, for the actual declaration
of any target-accepted kernel. The body can contain locals nested in branches and loops. -/
theorem kernel_body_entry {ps : List CdeTop.Param} {r : Cde.Scalar} {p : CdeTop.Kernel ps r} {ir : Program} {name : String}
    (xs : CdeTop.ProcArgs ps) (target : Target) (compiled : LLVMCde.compileKernel name p = .ok ir)
    (accepted : (ir.toLLVM target).isOk = true) (fits : (Invocation.ofInputs ps xs {}).Fits target.width) :
    let input := Invocation.ofInputs ps xs {}
    let env : Cde.Dim.Env := fun i => (CdeTop.ProcArgs.sizes ps xs)[i]?.getD 0
    let owner := Lean.Name.mkSimple name
    let start := ps.foldl parameterState {owner}
    ∃ (R : CdeTop.Operations.Relation (Semantics.kernelOperations env) LLVMCde.kernelOperations),
      ∃ a b ret final slots regs,
      let f := Build.finish owner (.scalar r) ret final
      let code := final.instructions (.ret (.var ret))
      let frame : Eval.Frame := ⟨f, code, regs, Array.replicate final.nextJoin none, input.memory.size⟩
      R.Assumptions (arguments env input) ∧ CdeTop.Operations.Derives R (.stm .closed (.scalar r)) a b ∧
      Semantics.evalKernel p xs = Semantics.executeWith env a ∧
      (LLVMCde.resultAction b).run start = .ok (ret, final) ∧ ir = #[f] ∧
      Prepared target.width input start final f slots regs ∧ WidthsChecked target.width f code ∧
      (∀ placement, Bindings R target.width input.memory 0 placement start.nextVar regs) ∧
      ∀ fuel, Eval.execute ir owner input.args (fuel + slots.length) input.memory target.width =
        Eval.run target.width ir fuel frame [] (input.memory ++ (slots.map StackSlot.block).toArray) := by
  let input := Invocation.ofInputs ps xs {}
  let owner := Lean.Name.mkSimple name
  let start : BuildState := ps.foldl parameterState {owner}
  obtain ⟨R,a,b,ret,t,regs,allowed,deriv,source,built,single,state,len,args,_,entered⟩ :=
    kernel_entry xs target.width compiled fits
  let f := Build.finish owner (.scalar r) ret t
  let k := t.instructions (.ret (.var ret))
  let frame := entryFrame owner r ret t regs input.memory.size
  obtain ⟨slots, allocation, order, ids⟩ := state.reserved
  obtain ⟨owns, allocs, _, _⟩ := parameter_prefix ps ({owner} : BuildState)
  have prologue : t.allocations = allocationCode owner slots := by
    rw [allocation, owns, allocs]
    rfl
  have ops (slot : StackSlot) (h : slot ∈ slots) : f.primitives[slot.operator]? = some (.alloc slot.element slot.count) :=
    (ids slot h).2.2
  have checked : WidthsChecked target.width f (t.allocations k) := WidthsChecked.of_singleton
    (name := owner) (by rfl) (single ▸ accepted)
  rw [prologue] at checked
  obtain ⟨sizes, body⟩ := widths_allocationCode (f := f) slots k ops checked
  let after := reservedRegisters regs input.memory.size slots
  have nr : start.nextVar = input.args.size := (parameter_layout xs owner target.width fits).next
  have room (slot : StackSlot) (h : slot ∈ slots) : slot.var.idx < regs.size := len ▸ (ids slot h).2.1
  have original : RegistersMatch input.args after := by
    intro i hi
    rw [show after[i]? = regs[i]? from reservedRegisters_other _ _ _ _ (fun x h => Nat.ne_of_lt
      (Nat.lt_of_lt_of_le hi (nr ▸ (ids x h).1)))]
    exact args i hi
  refine ⟨R,a,b,ret,t,slots,after,allowed,deriv,source,built,single,
    ⟨prologue, (reservedRegisters_size ..).trans len, original, order, ?_⟩, body, ?_, ?_⟩
  · intro i hi
    have mem := List.getElem_mem (l := slots) hi
    exact ⟨(ids _ mem).1,(ids _ mem).2.1,ops _ mem,sizes _ mem,reservedRegisters_slot slots regs _ order room i hi⟩
  · intro placement
    rw [nr]
    exact Bindings.ofArguments fits original allowed
  · intro fuel
    rw [entered]
    change Eval.run _ _ _ {frame with body := t.allocations k} [] input.memory = _
    rw [prologue]
    exact run_allocationCode target.width ir slots frame [] input.memory k fuel room ops sizes

end LeanGen.LLVM.Preservation
