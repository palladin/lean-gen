import LeanGen.LLVM.BodyCorrectness

/-! Compiler correctness for a standalone entry that borrows a writable scalar buffer. -/

set_option autoImplicit false
namespace LeanGen.LLVM.Preservation
open Cde (Dim Scalar Ty)
open Lean.IR (FnBody VarId)

/-- Marshal an initialized array as a caller-owned writable allocation. -/
def mutArrayInput (k : Scalar) (xs : Array k.denote) : Eval.Allocation :=
  .input (.scalar k) (xs.map fun x => .word (k.toBits x)) true

/-- The final buffer has the declared type, length, and decoded value at every index. -/
structure BufferResult (k : Scalar) (xs : Array k.denote) (block : Eval.Allocation) : Prop where
  element : block.element = .scalar k
  writable : block.writable = true
  size : block.cells.size = xs.size
  cell (i : Fin xs.size) : ∃ raw,
    block.cells[i.val]? = some (some raw) ∧ raw.decodeScalar k = some xs[i]

theorem word_of_decode_int {k : Cde.IntType} {x : k.denote} {raw : Eval.Value}
    (decoded : raw.decodeScalar (.int k) = some x) : raw = .word ((Scalar.int k).toBits x) := by
  cases raw with
  | word n =>
    apply congrArg Eval.Value.word
    rw [Cde.IntType.toBits_eq]
    exact (Eval.Value.decode_int_iff k n x).mp decoded
  | ptr | unit => cases decoded

/-- Every integer has a unique encoding, so agreement gives equality of the entire allocation. -/
theorem BufferResult.eq_int_input {k : Cde.IntType} {xs : Array k.denote} {block : Eval.Allocation}
    (h : BufferResult (.int k) xs block) : block = mutArrayInput (.int k) xs := by
  have cells : block.cells = (mutArrayInput (.int k) xs).cells := by
    apply Array.ext
    · simpa [mutArrayInput, Eval.Allocation.input] using h.size
    · intro i hi _
      let j : Fin xs.size := ⟨i, h.size ▸ hi⟩
      obtain ⟨raw, cell, decoded⟩ := h.cell j
      simpa [mutArrayInput, Eval.Allocation.input, j, word_of_decode_int decoded] using
        (Array.getElem?_eq_some_iff.mp cell).2
  cases block
  obtain ⟨rfl, rfl, _, _⟩ := h
  cases cells
  rfl

/-- Compare the scalar and the mutated allocation. Other caller allocations survive the call. -/
def MutArrayAgrees (k r : Scalar) (xs : Array k.denote) (source : Except Semantics.Fault (r.denote × Array k.denote))
    (ir : Program) (name : Lean.Name) (prior : Eval.Memory) (w : SizeWidth) : Prop :=
  let run fuel := Eval.execute ir name #[.word xs.size, .ptr prior.size 0] fuel (prior.push (mutArrayInput k xs)) w
  match source with
  | .ok (v, ys) => ∃ fuel raw block, run fuel = .ok (raw, prior.push block) ∧
      raw.decodeScalar r = some v ∧ BufferResult k ys block
  | .error .outOfBounds => ∃ fuel, run fuel = .error .aborted
  | .error .diverged => ∀ fuel, run fuel = .error .outOfFuel
  | .error .timeout | .error (.invalidProcedure _) => False

private theorem CallerPrefix.push {prior mem : Eval.Memory} (h : CallerPrefix prior mem)
    {block : Eval.Allocation} (found : mem[prior.size]? = some block) :
    CallerPrefix (prior.push block) mem := by
  obtain ⟨bound, value⟩ := Array.getElem?_eq_some_iff.mp found
  refine ⟨by simpa using Nat.succ_le_of_lt bound, ?_⟩
  intro i hi
  by_cases last : i = prior.size
  · subst i
    simpa using found
  · have before : i < prior.size := by simp at hi; omega
    simpa [Array.getElem_push_lt before] using h.stored i before

private def noOperands (env : Dim.Env) : BodyRelation env where
  exp _ _ _ _ := False
  stm _ _ _ _ := False
  proc _ _ _ _ := False
  symbol _ _ _ _ := False

/-- The borrowed argument occupies the first live slot. The prologue reserves all subsequent
slots for lexical locals. Register 1 already holds the argument's address on entry. -/
theorem mut_array_correct_of_widths {k r : Scalar} (p : CdeTop.MutArrayKernel k r) (name : String)
    (w : SizeWidth) (xs : Array k.denote) (prior : Eval.Memory) {fn : Function}
    (compiled : LLVMCde.compileMutArray name p = .ok fn) (widthsFit : fn.widthsFit w = true)
    (fits : (NativeType.scalar k).allocationFits w xs.size = true) :
    MutArrayAgrees k r xs (Semantics.runMutArray p xs) (Program.lower #[fn] w)
      (.mkSimple name) prior w := by
  let env : Dim.Env := fun i => if i = 0 then xs.size else 0
  let ty := Ty.array (.param 0) (.scalar k)
  let scope := Cde.Region.local ty .closed
  let owner := Lean.Name.mkSimple name
  let start := parameterState {owner} (.array k)
  let srcPtr : (Semantics.kernelOperations env).Exp scope (.ptr ty scope) := fun _ => .ok Cde.Location.fst
  let ptr : VarId := ⟨1⟩
  let dstPtr := LLVMCde.register (σ := scope) (t := .ptr ty scope) ptr
  let src := p.body (Semantics.backendWith env) (.here srcPtr)
  let dst := p.body LLVMCde.kernelOperations.toCde (.here dstPtr)
  have ctx : OpenContext (noOperands env) := ⟨fun h => h.elim, fun h => h.elim⟩
  have stmt := statement_preserved (ctx.bind srcPtr ptr (by exact inferInstance))
    (p.construction _ _ (noOperands env) (.param 0) scope srcPtr dstPtr)
  obtain ⟨_, _, compiled⟩ := CdeTop.exists_of_bind_eq_ok compiled
  change ((LLVMCde.resultAction dst).run start >>= _) = .ok fn at compiled
  obtain ⟨⟨ret,last⟩,built,same⟩ := CdeTop.exists_of_bind_eq_ok compiled
  cases same
  let f := Build.finish owner (.scalar r) ret last
  let ir : Program := #[f]
  let tail := FnBody.ret (.var ret)
  let code := last.instructions tail
  let block := mutArrayInput k xs
  let mem := prior.push block
  let args : Array Eval.Value := #[.word xs.size, .ptr prior.size 0]
  have actual := LLVMCde.statement_of_result built
  have state := stmt.state _ _ _ actual
  have bound := fits_length fits
  have empty : ParameterLayout w ({owner} : BuildState) #[] := ⟨rfl,rfl,rfl,by simp⟩
  have formals := (empty.push .size (.word xs.size) (decide_eq_true bound)).push .ptr (.ptr prior.size 0) rfl
  have layout : ParameterLayout w start args := ⟨formals.next, formals.params, formals.types, formals.register⟩
  have numbered (i : Nat) (hi : i < last.params.size) : last.params[i].x.idx = i := by
    simpa [state.params] using layout.numbered i (by rwa [← state.params])
  have found : ir.find? (·.decl.name == owner) = some f := by
    simp [ir, show f.decl.name = owner from rfl]
  obtain ⟨regs, room, read, enter⟩ := Eval.execute_parameters (f := f) (w := w) found
    (show f.decl = .fdecl owner last.params (.scalar r : NativeType).ir _ _ from rfl)
    ((congrArg Array.size state.params).trans layout.params) numbered (layout.next ▸ state.vars)
    (by change (last.paramTypes.zip args).all _ = true; rw [state.types]; exact layout.valid) mem
  let first := entryFrame owner r ret last regs mem.size
  obtain ⟨slots,allocations,ordered,ids⟩ := state.reserved
  have prologue : last.allocations = allocationCode owner slots := allocations
  have ops (s : StackSlot) (h : s ∈ slots) : f.primitives[s.operator]? = some (.alloc s.element s.count) :=
    (ids s h).2.2
  have widths : WidthsChecked w f (last.allocations code) :=
    WidthsChecked.of_widthsFit (name := owner) (by rfl) widthsFit
  rw [prologue] at widths
  obtain ⟨slotFits, bodyFits⟩ := widths_allocationCode slots code ops widths
  let afterRegs := reservedRegisters regs mem.size slots
  let frame : Eval.Frame := ⟨f,code,afterRegs,Array.replicate last.nextJoin none,mem.size⟩
  let memory := mem ++ (slots.map StackSlot.block).toArray
  let borrowed : StackSlot := ⟨ptr,0,.scalar k,xs.size⟩
  have order : (borrowed :: slots).Pairwise (fun a b => a.var.idx < b.var.idx) :=
    List.pairwise_cons.mpr ⟨fun s h => Nat.lt_of_lt_of_le (by decide : 1 < 2) (ids s h).1, ordered⟩
  let M : Machine := ⟨w,ir,[],shape frame,borrowed :: slots,prior,order⟩
  have slotRoom (s : StackSlot) (h : s ∈ slots) : s.var.idx < regs.size := room ▸ (ids s h).2.1
  have registers : RegistersMatch args afterRegs := by
    intro i hi
    rw [show afterRegs[i]? = regs[i]? from reservedRegisters_other _ _ _ _
      (fun s h => Nat.ne_of_lt (Nat.lt_of_lt_of_le hi (layout.next ▸ (ids s h).1)))]
    exact read i hi
  have prologueSteps : Steps w ir [] ⟨first,mem⟩ ⟨frame,memory⟩ slots.length := by
    intro fuel
    change Eval.run _ _ _ {first with body := last.allocations code} [] mem = _
    rw [prologue]
    exact run_allocationCode w ir slots first [] mem code fuel slotRoom ops slotFits
  obtain ⟨seq,emitted⟩ := state.code
  have exactCode : last.instructions = codePrefix seq := emitted
  let span : Span start last := ⟨seq, slots, state, emitted, allocations, ids⟩
  have installed : Installed M span := by
    refine ⟨rfl,?_,by simp [M,shape,frame], fun h => h, ?_,fun _ h => .tail _ h,?_⟩
    · change last.nextVar ≤ afterRegs.size
      simp [afterRegs, reservedRegisters_size, room]
    · change WidthsChecked w f (last.instructions tail) at bodyFits
      exact ((widths_prefix_iff ..).mp (exactCode ▸ bodyFits)).1
    · intro s h low _
      rcases List.mem_cons.mp h with rfl | rest
      · exact (by decide : ¬ 2 ≤ 1) low |>.elim
      · exact rest
  have based : Based start := ⟨⟨[],rfl⟩,⟨[],rfl⟩⟩
  have bufferAt : memory[prior.size]? = some block := by
    simp [memory, mem]
  have resident : Resident M afterRegs memory := by
    refine ⟨?_,?_,?_⟩
    · change CallerPrefix prior (prior.push block ++ _)
      rw [← Array.append_singleton, Array.append_assoc]
      exact CallerPrefix.append ..
    · intro i hi
      cases i with
      | zero => simpa [M,borrowed,ptr,args] using registers 1 (by change 1 < 2; decide)
      | succ i =>
        have hi' : i < slots.length := Nat.lt_of_succ_lt_succ hi
        simpa [M,afterRegs,mem,Nat.add_assoc,Nat.add_comm 1 i] using
          reservedRegisters_slot slots regs mem.size ordered slotRoom i hi'
    · intro i hi
      cases i with
      | zero => exact ⟨block,by simpa [M] using bufferAt,rfl,by simp [M,borrowed,block,mutArrayInput,Eval.Allocation.input],rfl,
            by simpa [M,block,mutArrayInput,Eval.Allocation.input] using fits⟩
      | succ i =>
        have hi' : i < slots.length := Nat.lt_of_succ_lt_succ hi
        refine ⟨slots[i].block, ?_,rfl,by simp [M, StackSlot.block],rfl,?_⟩
        · change memory[prior.size + (i+1)]? = _
          rw [show prior.size + (i+1) = mem.size + i by simp [mem]; omega]
          simp [memory, Array.getElem?_append_right, List.getElem?_eq_getElem hi']
        · simpa [M,StackSlot.block] using slotFits _ (List.getElem_mem hi')
  let places : Nat → Nat := fun _ => 0
  have closed : Environment (noOperands env) 0 places (σ := .closed) () M start afterRegs memory := by
    refine ⟨fun _ _ _ _ h => h.elim, fun h => h.elim, ?_, trivial, trivial,
      fun _ _ h => (Nat.not_lt_zero _ h).elim, Nat.le_refl _, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    intro i v h
    change (#[⟨0⟩] : Array VarId)[i]? = some v at h
    cases i with
    | zero => cases h; exact ⟨by change 0 < 2; decide,registers.lookup (by rfl),bound⟩
    | succ i => simp at h
  let place := enterSlot places .closed prior.size
  have loc : LocalCell .closed places (.scalar k) xs.size prior.size ptr M start afterRegs :=
    ⟨by change 1 < 2; decide,registers.lookup (by rfl), fun _ hi => (Nat.not_lt_zero _ hi).elim,
      0, Nat.zero_lt_succ _, by simp [M], rfl,rfl,rfl⟩
  have initial : StackRep env w place memory scope (xs.toVector, ()) := by
    refine ⟨trivial,⟨block,bufferAt,rfl,?_,?_⟩,block,bufferAt,?_⟩
    · simp [cellCount,env,ty,block,mutArrayInput,Eval.Allocation.input,Dim.eval]
    · simpa [block,mutArrayInput,Eval.Allocation.input] using fits
    · intro i
      have hi : i.val < xs.size := i.isLt
      refine ⟨.word (k.toBits xs[i.val]), ?_, Eval.Value.decodeScalar_toBits ..⟩
      simp [block,mutArrayInput,Eval.Allocation.input,cellCount,Array.getElem?_eq_getElem hi]
  have simulated := (stmt.runs place (xs.toVector, ())).execute actual based span M installed frame memory
    tail rfl resident (closed.extend loc initial)
  have pcStart : (⟨{frame with body := codePrefix span.code tail},memory⟩ : Configuration) = ⟨frame,memory⟩ := by
    change (⟨{frame with body := codePrefix seq tail},memory⟩ : Configuration) = _
    rw [← exactCode]
  rw [pcStart] at simulated
  have ran := prologueSteps.prepend simulated (Nat.zero_le _)
  change RunsTo _ _ _ _ (src (xs.toVector, ())) _ at ran
  have meaning : Semantics.runMutArray p xs =
      (src (xs.toVector, ())).map (fun (v, ys, _) => (v, ys.toArray)) := rfl
  rw [meaning]
  unfold MutArrayAgrees
  cases h : src (xs.toVector, ()) with
  | ok pair =>
    obtain ⟨v,ys,_⟩ := pair
    rw [h] at ran
    obtain ⟨cost,out,_,steps,pc,keep,live,final,_,raw,lookup,rep⟩ := ran
    obtain ⟨b, foundBlock, typed, length, writable, _⟩ := live.allocated 0 (Nat.zero_lt_succ _)
    have atBuffer : out.memory[prior.size]? = some b := by simpa [M] using foundBlock
    have base : out.frame.base = mem.size := congrArg FrameShape.base keep.layout
    have heap : out.memory.shrink out.frame.base = prior.push b := by
      rw [base, show mem.size = (prior.push b).size by simp [mem]]
      exact (live.caller.push atBuffer).shrink
    have finish := Eval.run_return (w := w) (p := ir) (f := out.frame) out.memory 0 lookup
    rw [heap] at finish
    change out.frame.body = .ret (.var ret) at pc
    rw [show {out.frame with body := .ret (.var ret)} = out.frame from by rw [← pc]] at finish
    refine ⟨1+cost,raw,b,?_,rep place (fun _ _ => rfl), typed,writable,?_,?_⟩
    · exact (Eval.execute_lower ..).trans ((enter _).trans ((steps 1).trans finish))
    · simpa [M,borrowed,env,Dim.eval] using length
    · obtain ⟨_,b',atB,stored⟩ := final.represented.2
      change out.memory[prior.size]? = some b' at atB
      rw [atBuffer] at atB
      cases atB
      intro i
      let j : Fin ((Dim.param 0).eval env) := ⟨i.val, by simpa using i.isLt⟩
      obtain ⟨raw, cell, decoded⟩ := stored j
      exact ⟨raw, by simpa [j,cellCount] using cell, decoded⟩
  | error fault =>
    rw [h] at ran
    cases fault with
    | outOfBounds =>
      obtain ⟨fuel,abort⟩ := ran
      exact ⟨fuel,(Eval.execute_lower ..).trans ((enter _).trans abort)⟩
    | diverged => exact fun fuel => (Eval.execute_lower ..).trans ((enter _).trans (ran fuel))
    | timeout | invalidProcedure => exact ran

/-- Successful target validation gives agreement on the returned scalar and caller-visible memory. -/
theorem mut_array_correct {k r : Scalar} (p : CdeTop.MutArrayKernel k r) (name : String)
    (target : Target) (xs : Array k.denote) (prior : Eval.Memory) {fn : Function}
    (compiled : LLVMCde.compileMutArray name p = .ok fn) (accepted : (Program.check #[fn] target).isOk = true)
    (fits : (NativeType.scalar k).allocationFits target.width xs.size = true) :
    MutArrayAgrees k r xs (Semantics.runMutArray p xs) (Program.lower #[fn] target.width)
      (.mkSimple name) prior target.width :=
  mut_array_correct_of_widths p name target.width xs prior compiled
    (Function.widthsFit_of_member (by simp) accepted) fits

end LeanGen.LLVM.Preservation
