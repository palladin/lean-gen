import LeanGen.LLVM.KernelPreservation

/-! Procedure examples for the target-width and construction hypotheses of compiler correctness. -/

set_option autoImplicit false

namespace LeanGen.LLVM.Preservation

set_option maxRecDepth 8192

/-- A standalone kernel with no arguments can observe a fixed dimension larger than a
32-bit size. Its source value and 64-bit execution agree. Every 32-bit execution faults. -/
theorem fixed_dimension_exceeds_target :
    ∃ (p : CdeTop.Kernel [] .u64) (ir : Program),
      LLVMCde.compileKernel "width_probe" p = .ok ir ∧
      (Semantics.runKernel "width_probe" p).map (fun f => f ()) = .ok (.ok (4_294_967_296 : UInt64)) ∧
      Eval.execute ir `width_probe #[] 3 #[] .w64 = .ok (.word 4_294_967_296, #[]) ∧
      ∀ fuel, Eval.execute ir `width_probe #[] fuel #[] .w32 =
        .error (match fuel with | 0 => .outOfFuel | _ + 1 => .invalid "invalid integer literal") := by
  let p : CdeTop.Kernel [] .u64 := .of fun C =>
    C.procBody (C.ret (C.sizeOps.toUInt64 (C.dim (.fixed 4_294_967_296))))
  let ir := (LLVMCde.compileKernel "width_probe" p).toOption.getD #[]
  refine ⟨p, ir, ?_, ?_, ?_, ?_⟩
  · rfl'
  · rfl'
  · rfl'
  · intro fuel
    cases fuel <;> rfl'

private def inspectLink (C : CdeTop) : C.Proc [] .u64 :=
  let probe := C.procBody (C.ret (C.lit (k := .u64) 0))
  let bit : UInt64 := if (C.bindProc #[] "probe" probe).isOk then 1 else 0
  C.procBody (C.ret (C.lit bit))

/-- Even a computable, nullary generator can observe whether its backend accepts a
declaration and use the answer to select a literal. It never inspects dimension types. -/
theorem not_all_procedures_uniform :
    ¬ ∀ p : (C : CdeTop) → C.Proc [] .u64, CdeTop.Uniform p := by
  intro allUniform
  let vars : CdeTop.Link.Variables LLVMCde.top.toCde :=
    { input := LLVMCde.boundVariable 0 ⟨0⟩, address := fun _ => LLVMCde.boundVariable 0 ⟨0⟩ }
  let accept : CdeTop.Link.Bind LLVMCde.top :=
    fun _ key body => LLVMCde.top.bindProc #[] key.name body
  let reject : CdeTop.Link.Bind LLVMCde.top := fun _ _ _ => .error "rejected"
  have same := CdeTop.Link.uniform_same_description (allUniform inspectLink) vars vars @accept @reject {}
  let literal : CdeTop.Link.Term → Nat
    | .app _ (.app _ (.app _ (.number n))) => n
    | _ => 0
  have yes : literal ((inspectLink (CdeTop.Link.top LLVMCde.top vars @accept)).describe {}) = 1 := by
    dsimp only [literal, vars, accept]
    cbv
  have no : literal ((inspectLink (CdeTop.Link.top LLVMCde.top vars @reject)).describe {}) = 0 := by
    dsimp only [literal, vars, reject]
    cbv
  exact Nat.one_ne_zero (yes.symm.trans ((congrArg literal same).trans no))

/-- Call the generated declaration with the length and read-only buffer of the source call. -/
def executeArray (program : Program) (name : Lean.Name) (xs : Array UInt64)
    (fuel : Nat) (width : SizeWidth) : Except Eval.Fault Eval.Value :=
  let memory := #[Eval.Allocation.uint64Input xs]
  (Eval.execute program name #[.word xs.size, .ptr 0 0] fuel memory width).map Prod.fst

/-- The success direction of source-to-IR preservation for one read-only array signature. -/
def PreservesArrayReturns (body : CdeTop.Kernel [.array .u64] .u64) (width : SizeWidth) : Prop :=
  ∀ (program : Program) (xs : Array UInt64) (v : UInt64),
    LLVMCde.compileKernel "probe" body = .ok program →
    xs.size < 2 ^ width.bits →
    (Semantics.runKernel "probe" body).map (fun f => f xs) = .ok (.ok v) →
    ∃ fuel, executeArray program `probe xs fuel width = .ok (.word v.toNat)

private def chooseDimension (fixed param : UInt32) : Cde.PairKernel .u32 := fun C {n _} _ _ =>
  C.ret (C.lit (match n with | .fixed _ => fixed | .param _ => param))

/-- Two computable kernels produce identical IR for symbolic array parameters. The direct
array helper supplies fixed dimensions, where the generators select different literals. -/
theorem pair_kernels_same_ir_different_results :
    ∃ p q : Cde.PairKernel .u32,
      LLVMCde.compilePair "probe" p = LLVMCde.compilePair "probe" q ∧
      ∀ xs ys : Array UInt32,
        let run := fun (k : Cde.PairKernel .u32) => Semantics.execute (k Semantics.backend
          (Semantics.array (t := .u32) xs) (Semantics.array (t := .u32) ys))
        run p = .ok 1 ∧ run q = .ok 0 := by
  refine ⟨chooseDimension 1 0, chooseDimension 0 0, ?_, ?_⟩
  · rfl
  · intro xs ys
    exact ⟨rfl, rfl⟩

/-- Observe the array's length through the object-language operations supplied by `Cde`. -/
def nonemptyArray : CdeTop.Kernel [.array .u64] .u64 := .of fun C =>
  C.argArray "xs" fun xs => C.procBody (C.ret (C.cond
    (C.indexLt (C.index 0) (C.arrayLen xs)) (C.lit 1) (C.lit 0)))

private theorem source_nonempty (xs : Array UInt64) :
    (Semantics.runKernel "probe" nonemptyArray).map (fun f => f xs) =
      .ok (.ok (if 0 < xs.size then 1 else 0)) := by
  with_unfolding_all
    apply congrArg Except.ok
    change (if h : xs.size = xs.size then _ else _) = _
    rw [dite_eq_left rfl]
    change Except.map Prod.fst ((if decide (0 < xs.size) then .ok (1 : UInt64) else .ok 0) >>=
      fun x => pure (x, ())) = .ok _
    split <;> rename_i h <;> simp_all <;> rfl

private def compiledNonempty := LLVMCde.compileKernel "probe" nonemptyArray

private theorem compiled_nonempty (n : Nat) (w : SizeWidth) (h : n < 2 ^ w.bits)
    (memory : Eval.Memory) :
    (compiledNonempty.map fun p =>
      (Eval.execute p `probe #[.word n, .ptr 0 0] 7 memory w).map Prod.fst) =
      .ok (.ok (.word (if 0 < n then 1 else 0))) := by
  with_unfolding_all
    apply congrArg Except.ok
    let args := (#[.size, .ptr] : Array NativeType).zip (#[.word n, .ptr 0 0] : Array Eval.Value)
    change Except.map Prod.fst (if args.all _ then _ else _) = _
    split
    · cases w <;> cases n <;> rfl'
    · next invalid =>
      exfalso
      apply invalid
      rw [Array.all_eq_true]
      intro i bound
      change i < 2 at bound
      have slots : i = 0 ∨ i = 1 := by omega
      rcases slots with rfl | rfl
      · exact decide_eq_true h
      · rfl

/-- The IR branch and join agree with the source conditional for every representable length. -/
theorem nonempty_array_preserves_returns (width : SizeWidth) :
    PreservesArrayReturns nonemptyArray width := by
  intro program xs v compiled fits source
  rw [source_nonempty] at source
  have value : v = (if 0 < xs.size then 1 else 0 : UInt64) := by simpa using source.symm
  subst v
  have result := compiled_nonempty xs.size width fits
  change compiledNonempty = .ok program at compiled
  rw [compiled] at result
  refine ⟨7, ?_⟩
  have bits : (if 0 < xs.size then 1 else 0 : UInt64).toNat =
      (if 0 < xs.size then 1 else 0 : Nat) := by split <;> rfl
  rw [bits]
  exact Except.ok.inj (result _)

namespace CheckedLoop

/-- Zero returns, one loops forever, and every other input fails the bounds check. -/
def kernel : CdeTop.Kernel [.base .u8] .u8 := .of fun C =>
  C.argBase "x" fun x => C.procBody (C.seq (C.while_ (C.equal x (C.lit 1)) C.unit)
    (C.ret (C.check (C.equal x (C.lit 0)) x)))
def outcome (x : UInt8) : Except Semantics.Fault UInt8 :=
  if x = 1 then .error .diverged else if x = 0 then .ok x else .error .outOfBounds
private theorem source (x : UInt8) : Semantics.kernelFunction kernel x = outcome x := by
  let guard : Semantics.Exp Unit .bool := fun _ => .ok (x == 1)
  let body : Semantics.Stm Unit .unit := fun s => .ok ((), s)
  change Except.map Prod.fst (Semantics.whileLoop guard body () >>= fun ⟨_, s⟩ => _) = _
  by_cases one : x = 1
  · subst x
    rw [Semantics.whileLoop_diverges_of_fixed_state guard body () rfl rfl]
    rfl
  · rw [Semantics.whileLoop_stop guard body () (by simp [guard, one])]
    by_cases zero : x = 0
    · subst x; rfl
    · change Except.map Prod.fst ((if x == 0 then .ok x else .error Semantics.Fault.outOfBounds) >>= fun a => .ok (a, ())) = _
      simp [zero, one, outcome, Except.map]

/-- The general theorem specializes to this loop for every byte and accepted target. -/
theorem kernel_correct : KernelCorrect kernel :=
  LeanGen.LLVM.Preservation.kernel_correct kernel

/-- Zero returns, one exhausts every finite IR budget, and other bytes abort. -/
theorem agrees (name : String) (target : Target) (ir : Program) (x : UInt8)
    (compiled : LLVMCde.compileKernel name kernel = .ok ir) (accepted : (ir.check target).isOk) :
    Agrees .u8 (outcome x) (ir.lower target.width) (.mkSimple name) (Invocation.ofInputs [.base .u8] x {}) target.width := by
  have fits : (Invocation.ofInputs [.base .u8] x {}).Fits target.width := by
    simp [Invocation.Fits, Invocation.ofInputs, CdeTop.ProcArgs.foldl, Invocation.push]
  obtain ⟨f, run, agree⟩ := kernel_correct name target ir x compiled accepted fits
  rw [runKernel_of_compileKernel compiled] at run
  cases run
  change Agrees .u8 (Semantics.kernelFunction kernel x) _ _ _ _ at agree
  rwa [source] at agree

end CheckedLoop
end LeanGen.LLVM.Preservation
