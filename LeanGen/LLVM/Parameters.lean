import LeanGen.LLVM.Correctness

/-! Opening the supported parameter binders simultaneously in the source evaluator and native compiler. -/

set_option autoImplicit false
namespace LeanGen.LLVM.Preservation
open CdeTop (Param ProcArgs)
open CdeTop.Operations (Derives)
open Lean.IR (VarId)

/-- The state after allocating a native formal at the next SSA variable. -/
def formalState (s : BuildState) (t : NativeType) : BuildState :=
  { s with nextVar := s.nextVar+1, params := s.params.push ⟨⟨s.nextVar⟩, false, t.ir⟩,
           paramTypes := s.paramTypes.push t }

/-- Scalar formals occupy one register. Arrays occupy a length register and a pointer register. -/
def parameterState (s : BuildState) : Param → BuildState
  | .base k => formalState s (.scalar k)
  | .array _ => { formalState (formalState s .size) .ptr with dimensions := s.dimensions.push ⟨s.nextVar⟩ }

private structure Prefix (small large : Invocation) : Prop where
  args {i : Nat} {v : Eval.Value} : small.args[i]? = some v → large.args[i]? = some v
  memory {i : Nat} {b : Eval.Allocation} : small.memory[i]? = some b → large.memory[i]? = some b

private theorem keep_push {α : Type} {a : Array α} {i : Nat} {x : α} (h : a[i]? = some x) (y : α) :
    (a.push y)[i]? = some x := by
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp h
  exact Array.getElem?_push_lt hi

private theorem prefix_push (inv : Invocation) (p : Param) (x : p.Input) : Prefix inv (inv.push p x) := by
  cases p with
  | base _ => exact ⟨fun h => keep_push h _, id⟩
  | array _ => exact ⟨fun h => keep_push (keep_push h _) _, fun h => keep_push h _⟩

private theorem prefix_ofInputs (ps : List Param) (xs : ProcArgs ps) (initial : Invocation) :
    Prefix initial (Invocation.ofInputs ps xs initial) := by
  induction ps generalizing initial with
  | nil => exact ⟨id, id⟩
  | cons p ps ih =>
    rw [Invocation.ofInputs, ProcArgs.foldl_cons]
    let pair := ProcArgs.uncons p ps xs
    have first := prefix_push initial p pair.1
    have rest := ih pair.2 (initial.push p pair.1)
    exact ⟨fun h => rest.args (first.args h), fun h => rest.memory (first.memory h)⟩

theorem Invocation.keeps_allocation (ps : List Param) (xs : ProcArgs ps) (initial : Invocation)
    {i : Nat} {b : Eval.Allocation} (stored : initial.memory[i]? = some b) :
    (ofInputs ps xs initial).memory[i]? = some b := (prefix_ofInputs ps xs initial).memory stored

/-- Each paired operand refers to an actual ABI argument. Array witnesses retain the caller's
original allocation and its length, even when there are scalar parameters between buffers. -/
inductive Argument (env : Cde.Dim.Env) (input : Invocation) : (σ : Cde.Region) → (t : Cde.Ty) →
    (Semantics.kernelOperations env).Exp σ t → LLVMCde.kernelOperations.Exp σ t → Prop where
  | scalar (k : Cde.Scalar) (x : k.denote) (id : Nat) : input.args[id]? = some (.word (k.toBits x)) →
      Argument env input .closed (.scalar k) (fun _ => .ok x) (LLVMCde.register ⟨id⟩)
  | array (k : Cde.Scalar) (xs : Array k.denote) (slot id : Nat) (len : xs.size = env slot) :
      input.args[id]? = some (.word xs.size) → input.args[id+1]? = some (.ptr slot 0) →
      input.memory[slot]? = some (.input (.scalar k) (xs.map (fun x => .word (k.toBits x)))) →
      Argument env input .closed (.array (.param slot) (.scalar k))
        (fun _ => .ok (xs.toVector.cast len)) (LLVMCde.register ⟨id+1⟩)

def arguments (env : Cde.Dim.Env) (input : Invocation) :
    CdeTop.Operations.Relation (Semantics.kernelOperations env) LLVMCde.kernelOperations where
  exp := Argument env input
  stm _ _ _ _ := False
  proc _ _ _ _ := False
  symbol _ _ _ _ := False

/-- After applying all the formal parameters, both interpreters run statements built by the
same scoped derivation. Only the paired source values and actual ABI registers are free. -/
structure OpenBody (env : Cde.Dim.Env) (r : Cde.Scalar) (input : Invocation) (s : BuildState)
    (source : Except Semantics.Fault r.denote) (native : Except String (VarId × BuildState)) : Prop where
  opened : ∃ (R : CdeTop.Operations.Relation (Semantics.kernelOperations env) LLVMCde.kernelOperations)
    (a : (Semantics.kernelOperations env).Stm .closed (.scalar r)) (b : LLVMCde.kernelOperations.Stm .closed (.scalar r)),
    R.Assumptions (arguments env input) ∧ Derives R (.stm .closed (.scalar r)) a b ∧
    source = Semantics.executeWith env a ∧ native = (LLVMCde.resultAction b).run s

private theorem specialize {env : Cde.Dim.Env} {r : Cde.Scalar} {input : Invocation}
    (sizes : ∀ i b, input.memory[i]? = some b → env i = b.cells.size) (ps : List Param) (xs : ProcArgs ps)
    (start : Invocation) (s : BuildState) (regs : s.nextVar = start.args.size) (dims : s.dimensions.size = start.memory.size)
    (complete : Invocation.ofInputs ps xs start = input)
    {R : CdeTop.Operations.Relation (Semantics.kernelOperations env) LLVMCde.kernelOperations}
    {a : (Semantics.kernelOperations env).Proc ps r} {b : LLVMCde.kernelOperations.Proc ps r}
    (fromArgs : R.Assumptions (arguments env input)) (h : Derives R (.proc ps r) a b) :
    OpenBody env r input (ps.foldl parameterState s) (Semantics.applyBody ps (a s.dimensions.size) xs)
      ((LLVMCde.procedureAction b).run s) := by
  induction ps generalizing s start R with
  | nil => cases h with | procBody statement => exact ⟨_, _, _, fromArgs, statement, rfl, rfl⟩
  | cons p ps ih =>
    let pair := ProcArgs.uncons p ps xs
    have tail : Invocation.ofInputs ps pair.2 (start.push p pair.1) = input := by
      simpa only [Invocation.ofInputs, ProcArgs.foldl_cons, pair] using complete
    have incl : Prefix (start.push p pair.1) input := by rw [← tail]; exact prefix_ofInputs ..
    rw [Semantics.applyBody_cons]
    cases p with
    | base k =>
      cases h with | argBase hint next =>
        let x := pair.1
        let y := LLVMCde.register (σ := .closed) (t := .scalar k) ⟨s.nextVar⟩
        have read : input.args[s.nextVar]? = some (.word (k.toBits x)) := by
          apply incl.args
          simp [Invocation.push, regs, x]
        exact ih pair.2 (start.push (.base k) x) (parameterState s (.base k))
          (by simp [parameterState, formalState, Invocation.push, regs]) dims tail
          (fromArgs.bind (show Argument env input _ _ _ y from .scalar k x _ read)) (next (y := y))
    | array k =>
      cases h with | argArray hint next =>
        let xs' := pair.1
        let slot := s.dimensions.size
        let y := LLVMCde.register (σ := .closed) (t := .array (.param slot) (.scalar k)) ⟨s.nextVar+1⟩
        have lengthArg : input.args[s.nextVar]? = some (.word xs'.size) := by
          apply incl.args
          simp [Invocation.push, regs, xs', Array.getElem?_push]
        have pointerArg : input.args[s.nextVar+1]? = some (.ptr slot 0) := by
          apply incl.args
          rw [regs, show slot = start.memory.size from dims]
          simpa only [Invocation.push, xs', Array.size_push] using (Array.getElem?_push_size
            (xs := start.args.push (.word xs'.size)) (x := .ptr start.memory.size 0))
        have block : input.memory[slot]? = some (.input (.scalar k) (xs'.map (fun x => .word (k.toBits x)))) := by
          apply incl.memory
          simp [Invocation.push, slot, dims, xs']
        have len : xs'.size = env slot := by simpa [Eval.Allocation.input] using (sizes _ _ block).symm
        have body := ih pair.2 (start.push (.array k) xs') (parameterState s (.array k))
          (by simp [parameterState, formalState, Invocation.push, regs])
          (by simp [parameterState, Invocation.push, dims]) tail
          (fromArgs.bind (show Argument env input _ _ _ y from .array k xs' slot _ len lengthArg pointerArg block))
          (next (.param slot) (y := y))
        rw [Semantics.kernel_argArray (length := len)]
        have slotNext : (parameterState s (.array k)).dimensions.size = slot + 1 := by simp [parameterState, slot]
        rw [slotNext] at body
        exact body

/-- Every checked kernel reaches matching source and compiler bodies with all of its actual
parameters substituted. This holds for any arity, sequence of scalar and buffer types, and name. -/
theorem kernel_open_body {ps : List Param} {r : Cde.Scalar} (p : CdeTop.Kernel ps r) (xs : ProcArgs ps) (owner : Lean.Name) :
    let input := Invocation.ofInputs ps xs {}
    let env : Cde.Dim.Env := fun i => (ProcArgs.sizes ps xs)[i]?.getD 0
    OpenBody env r input (ps.foldl parameterState {owner}) (Semantics.evalKernel p xs) ((LLVMCde.kernelBody p).run {owner}) := by
  let input := Invocation.ofInputs ps xs {}
  let env : Cde.Dim.Env := fun i => (ProcArgs.sizes ps xs)[i]?.getD 0
  have sizes : ∀ i b, input.memory[i]? = some b → env i = b.cells.size := by
    intro i b found
    have eq : input.memory.map (·.cells.size) = ProcArgs.sizes ps xs := by
      simpa [input] using Invocation.input_sizes ps xs {}
    simp [env, ← eq, Array.getElem?_map, found]
  let R := arguments env input
  exact specialize sizes ps xs {} {owner} rfl rfl rfl (R := R) ⟨id, id⟩ (p.construction _ _ R)
/-- The parameter declarations and their matching raw arguments at a procedure entry. -/
structure ParameterLayout (w : SizeWidth) (s : BuildState) (args : Array Eval.Value) : Prop where
  next : s.nextVar = args.size
  params : s.params.size = args.size
  types : s.paramTypes.size = args.size
  register (i : Nat) (v : Eval.Value) : args[i]? = some v → ∃ t,
    s.paramTypes[i]? = some t ∧ s.params[i]? = some ⟨⟨i⟩, false, t.ir⟩ ∧ Eval.fits w t v = true

theorem ParameterLayout.push {w : SizeWidth} {s : BuildState} {args : Array Eval.Value} (layout : ParameterLayout w s args)
    (t : NativeType) (v : Eval.Value) (fits : Eval.fits w t v = true) : ParameterLayout w (formalState s t) (args.push v) where
  next := by simp [formalState, layout.next]
  params := by simp [formalState, layout.params]
  types := by simp [formalState, layout.types]
  register i x valid := by
    by_cases same : i = args.size
    · subst i
      rw [Array.getElem?_push_size] at valid
      cases valid
      refine ⟨t, ?_, ?_, fits⟩
      · change (s.paramTypes.push t)[args.size]? = some t
        rw [← layout.types]; exact Array.getElem?_push_size
      · have idx := layout.next.trans layout.params.symm
        change (s.params.push ⟨⟨s.nextVar⟩, false, t.ir⟩)[args.size]? = some ⟨⟨args.size⟩, false, t.ir⟩
        rw [← layout.params, idx]; exact Array.getElem?_push_size
    · rw [Array.getElem?_push, ite_eq_right same] at valid
      obtain ⟨ty, kind, param, good⟩ := layout.register i x valid
      refine ⟨ty, ?_, ?_, good⟩ <;> simp [formalState, Array.getElem?_push, layout.params, layout.types, same, kind, param]

theorem ParameterLayout.numbered {w : SizeWidth} {s : BuildState} {args : Array Eval.Value} (h : ParameterLayout w s args)
    (i : Nat) (hi : i < s.params.size) : s.params[i].x.idx = i := by
  have atArg : i < args.size := h.params ▸ hi
  obtain ⟨t, _, given, _⟩ := h.register i args[i] (Array.getElem?_eq_getElem atArg)
  exact congrArg (fun p : Lean.IR.Param => p.x.idx) (Array.getElem?_eq_some_iff.mp given).2

theorem ParameterLayout.valid {w : SizeWidth} {s : BuildState} {args : Array Eval.Value} (h : ParameterLayout w s args) :
    (s.paramTypes.zip args).all (fun (t, v) => Eval.fits w t v) = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have lim : i < args.size := by simpa [h.types] using hi
  obtain ⟨t, kind, _, good⟩ := h.register i args[i] (Array.getElem?_eq_getElem lim)
  simpa [Array.getElem_zip, (Array.getElem?_eq_some_iff.mp kind).2] using good

private theorem fits_length {w : SizeWidth} {t : NativeType} {n : Nat} (fits : t.allocationFits w n = true) : n < 2 ^ w.bits := by
  simp [NativeType.allocationFits] at fits
  have bytes : 0 < t.width w / 8 := by omega
  have extent := Nat.le_mul_of_pos_right n bytes
  have limit := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le w.bits 1)
  omega

private theorem prepare {w : SizeWidth} (ps : List Param) (xs : ProcArgs ps) (initial : Invocation) (s : BuildState)
    (before : ParameterLayout w s initial.args) (fits : (Invocation.ofInputs ps xs initial).Fits w) :
    ParameterLayout w (ps.foldl parameterState s) (Invocation.ofInputs ps xs initial).args := by
  induction ps generalizing s initial with
  | nil => exact before
  | cons p ps ih =>
    let pair := ProcArgs.uncons p ps xs
    let now := initial.push p pair.1
    have split : Invocation.ofInputs (p :: ps) xs initial = Invocation.ofInputs ps pair.2 now := ProcArgs.foldl_cons ..
    rw [split] at fits ⊢
    apply ih _ now _ _ fits
    cases p with
    | base k => exact before.push (.scalar k) (.word (k.toBits pair.1)) (decide_eq_true (k.toBits_lt _))
    | array k =>
      have block : now.memory[initial.memory.size]? = some (.input (.scalar k) (pair.1.map (fun x => .word (k.toBits x)))) := by
        simp [now, Invocation.push]
      have found := Array.getElem?_eq_some_iff.mp ((prefix_ofInputs ps pair.2 now).memory block)
      have accepted := Array.all_eq_true.mp fits _ found.1
      rw [found.2] at accepted
      have len : pair.1.size < 2^w.bits := by simpa [Eval.Allocation.input] using fits_length accepted
      have size := before.push .size (.word pair.1.size) (decide_eq_true len)
      have both := size.push .ptr (.ptr initial.memory.size 0) rfl
      exact ⟨both.next, both.params, both.types, both.register⟩

/-- Actual formals for any supported parameter signature satisfy the IR machine's ABI check,
use consecutive SSA variables, and pass all scalar values at their declared widths. -/
theorem parameter_layout {ps : List Param} (xs : ProcArgs ps) (owner : Lean.Name) (w : SizeWidth)
    (fits : (Invocation.ofInputs ps xs {}).Fits w) :
    ParameterLayout w (ps.foldl parameterState {owner}) (Invocation.ofInputs ps xs {}).args :=
  prepare ps xs {} {owner} ⟨rfl,rfl,rfl, by simp⟩ fits

private structure DimensionLayout (s : BuildState) (input : Invocation) : Prop where
  vars : s.nextVar = input.args.size
  dims : s.dimensions.size = input.memory.size
  sizes (i : Nat) (v : VarId) : s.dimensions[i]? = some v → ∃ block, input.memory[i]? = some block ∧
    input.args[v.idx]? = some (.word block.cells.size)

private theorem DimensionLayout.push {s : BuildState} {input : Invocation} (h : DimensionLayout s input)
    (p : Param) (x : p.Input) : DimensionLayout (parameterState s p) (input.push p x) := by
  have kept := prefix_push input p x
  cases p with
  | base k =>
    refine ⟨by simp [parameterState, formalState, Invocation.push, h.vars],h.dims,?_⟩
    intro i v hv
    obtain ⟨b, found, read⟩ := h.sizes i v hv
    exact ⟨b, kept.memory found, kept.args read⟩
  | array k =>
    refine ⟨by simp [parameterState, formalState, Invocation.push, h.vars],
      by simp [parameterState, Invocation.push, h.dims],?_⟩
    intro i v hv
    change (s.dimensions.push ⟨s.nextVar⟩)[i]? = some v at hv
    by_cases new : i = s.dimensions.size
    · subst i
      rw [Array.getElem?_push_size] at hv
      cases hv
      refine ⟨.input (.scalar k) (x.map fun y => .word (k.toBits y)), ?_, ?_⟩
      · simp [Invocation.push, h.dims]
      · simp [Invocation.push, h.vars, Eval.Allocation.input, Array.getElem?_push]
    · rw [Array.getElem?_push, ite_eq_right new] at hv
      obtain ⟨b, found, read⟩ := h.sizes i v hv
      exact ⟨b,kept.memory found,kept.args read⟩

private theorem dimensionLayout (ps : List Param) (xs : ProcArgs ps) (initial : Invocation) (s : BuildState)
    (before : DimensionLayout s initial) :
    DimensionLayout (ps.foldl parameterState s) (Invocation.ofInputs ps xs initial) := by
  induction ps generalizing s initial with
  | nil => exact before
  | cons p ps ih =>
    rw [Invocation.ofInputs, ProcArgs.foldl_cons]
    exact ih _ _ _ (before.push _ _)

/-- Looking up any dynamic dimension yields the ABI register holding that source length.
This also covers references to a dimension by slot independently of the array expression. -/
theorem parameter_dimension {ps : List Param} (xs : ProcArgs ps) (owner : Lean.Name) (w : SizeWidth)
    (fit : (Invocation.ofInputs ps xs {}).Fits w) (i : Nat) (v : VarId)
    (atDim : (ps.foldl parameterState {owner}).dimensions[i]? = some v) :
    let n := (ProcArgs.sizes ps xs)[i]?.getD 0
    (Invocation.ofInputs ps xs {}).args[v.idx]? = some (.word n) ∧ n < 2 ^ w.bits := by
  have layout := dimensionLayout ps xs {} ({owner} : BuildState) ⟨rfl,rfl,by simp⟩
  obtain ⟨block, found, val⟩ := layout.sizes i v atDim
  have sizes : (Invocation.ofInputs ps xs {}).memory.map (·.cells.size) = ProcArgs.sizes ps xs := by
    simpa using Invocation.input_sizes ps xs {}
  rw [← sizes, Array.getElem?_map, found]
  have atSlot := Array.getElem?_eq_some_iff.mp found
  have ok := Array.all_eq_true.mp fit i atSlot.1
  rw [atSlot.2] at ok
  exact ⟨val, fits_length ok⟩

end LeanGen.LLVM.Preservation
