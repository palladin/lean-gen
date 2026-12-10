import LeanGen.LLVM.BodyCorrectness

/-! Specialization of a linked procedure at the actual scalar words, array addresses and dimensions. -/

set_option autoImplicit false
namespace LeanGen.LLVM.Preservation
open Cde (Dim Scalar)
open CdeTop (Param)
open CdeTop.Operations (Derives)
open Lean.IR (VarId)

/-- Invariants accumulated by opening the declared formals of one procedure. The heap
can contain caller locals and the same allocation can satisfy several array parameters. -/
structure Formals {env : Dim.Env} (ir : Program) (w : SizeWidth) (mem : Eval.Memory)
    (s : BuildState) (args : Array Eval.Value) (R : BodyRelation env) : Prop where
  layout : ParameterLayout w s args
  context : OpenContext R
  symbols {ps r a b} : R.symbol ps r a b → Callee w ir ps r a (LLVMCde.symbolFunction b)
  bindings (regs : Eval.Registers) (read : RegistersMatch args regs) (vars : Nat)
      (room : s.nextVar ≤ vars) (slots : Nat → Nat) : Bindings R w mem 0 slots vars regs
  dimensions (i : Nat) (v : VarId) (atDim : s.dimensions[i]? = some v) :
    args[v.idx]? = some (.word (env i)) ∧ env i < 2 ^ w.bits

private theorem kept_push {α : Type} {a : Array α} {i : Nat} {x : α}
    (h : a[i]? = some x) (y : α) : (a.push y)[i]? = some x := by
  obtain ⟨hi,rfl⟩ := Array.getElem?_eq_some_iff.mp h
  exact Array.getElem?_push_lt hi

private theorem registers_pop {args : Array Eval.Value} {regs : Eval.Registers} {v : Eval.Value}
    (h : RegistersMatch (args.push v) regs) : RegistersMatch args regs := by
  intro i hi
  simpa only [Array.getElem_push_lt hi] using h i (by simp; omega)

variable {env : Dim.Env} {w : SizeWidth} {ir : Program} {mem : Eval.Memory} {R : BodyRelation env}
variable {s : BuildState} {args : Array Eval.Value}

private theorem Formals.base (formals : Formals ir w mem s args R) (k : Scalar) (x : k.denote)
    (raw : Eval.Value) (rep : raw.decodeScalar k = some x) :
    Formals ir w mem (parameterState s (.base k)) (args.push raw)
      (R.bind (σ := .closed) (t := .scalar k) (fun _ => .ok x) (LLVMCde.register ⟨s.nextVar⟩)) := by
  have fits : Eval.fits w (.scalar k) raw = true := by
    cases raw with
    | word n => exact decide_eq_true ((Eval.Value.decode_word_iff ..).mp rep).1
    | ptr | unit => cases rep
  refine ⟨formals.layout.push _ _ fits,formals.context.bind _ _ (.scalar _),formals.symbols,?_,?_⟩
  · intro regs read vars room slots
    have old := formals.bindings regs (registers_pop read) vars (Nat.le_trans (Nat.le_succ _) room) slots
    have atArg : (args.push raw)[s.nextVar]? = some raw := formals.layout.next ▸ Array.getElem?_push_size
    exact old.bind (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) room) (read.lookup atArg) (fun _ _ => rep)
  · intro i v h
    obtain ⟨value,width⟩ := formals.dimensions i v h
    exact ⟨kept_push value _,width⟩

private theorem Formals.array (formals : Formals ir w mem s args R) (k : Scalar) (xs : Array k.denote)
    (raw : Eval.Value) (view : BufferView w mem k xs raw) (len : xs.size = env s.dimensions.size) :
    Formals ir w mem (parameterState s (.array k)) ((args.push (.word xs.size)).push raw)
      (R.bind (σ := .closed) (t := .array (.param s.dimensions.size) (.scalar k))
        (fun _ => .ok (xs.toVector.cast len)) (LLVMCde.register ⟨s.nextVar+1⟩)) := by
  let head := args.push (.word xs.size)
  let ids := head.push raw
  have layout := (formals.layout.push .size (.word xs.size) (decide_eq_true view.length_fits)).push .ptr raw view.pointer
  have readLen : ids[s.nextVar]? = some (.word xs.size) :=
    kept_push (formals.layout.next ▸ Array.getElem?_push_size) raw
  have readPtr : ids[s.nextVar+1]? = some raw := by
    rw [formals.layout.next]
    exact (Array.size_push (xs := args) (v := .word xs.size)) ▸ (Array.getElem?_push_size (xs := head))
  refine ⟨⟨layout.next,layout.params,layout.types,layout.register⟩,formals.context.bind _ _ (.array (.scalar _)),
    formals.symbols,?_,?_⟩
  · intro regs read vars room slots
    change s.nextVar+1+1 ≤ vars at room
    have old := formals.bindings regs (registers_pop (registers_pop read)) vars (by omega) slots
    apply old.bind (id := ⟨s.nextVar+1⟩) (by exact room) (read.lookup readPtr)
    intro place _
    apply bufferView_iff_captured.mp
    simpa using view
  · intro i v h
    change (s.dimensions.push ⟨s.nextVar⟩)[i]? = some v at h
    by_cases new : i = s.dimensions.size
    · subst i
      rw [Array.getElem?_push_size] at h
      cases h
      rw [← len]
      exact ⟨readLen,view.length_fits⟩
    · rw [Array.getElem?_push, ite_eq_right new] at h
      obtain ⟨val,width⟩ := formals.dimensions i v h
      exact ⟨kept_push (kept_push val _) _,width⟩

private theorem sizes_keep {ps : List Param} (xs : Actuals w mem ps)
    (start : Array Nat) {i v : Nat} (h : start[i]? = some v) : (xs.sizes start)[i]? = some v := by
  induction xs generalizing start with
  | nil => exact h
  | base _ _ _ _ ih => exact ih start h
  | array x _ _ _ ih => exact ih _ (kept_push h x.size)

/-- The two procedures reach corresponding open statements after consuming all formals.
The derivation records free symbols for calls as well as register bindings for parameters. -/
theorem open_procedure {ps : List Param} {r : Scalar} (xs : Actuals w mem ps)
    (formals : Formals ir w mem s args R) (sizes : Array Nat) (dimCount : s.dimensions.size = sizes.size)
    (dims : ∀ i, env i = (xs.sizes sizes)[i]?.getD 0)
    {a : (Semantics.kernelOperations env).Proc ps r} {b : LLVMCde.kernelOperations.Proc ps r}
    (construction : Derives R (.proc ps r) a b) :
    ∃ (S : BodyRelation env) (src : (Semantics.kernelOperations env).Stm .closed (.scalar r))
      (dst : LLVMCde.kernelOperations.Stm .closed (.scalar r)),
      Formals ir w mem (ps.foldl parameterState s) (xs.raw args) S ∧
      Derives S (.stm .closed (.scalar r)) src dst ∧
      xs.apply (a s.dimensions.size) = Semantics.executeWith env src ∧
      (LLVMCde.procedureAction b).run s = (LLVMCde.resultAction dst).run (ps.foldl parameterState s) := by
  induction xs generalizing s args R sizes with
  | nil => cases construction with | procBody d => exact ⟨_,_,_,formals,d,rfl,rfl⟩
  | base x raw value rest ih =>
    cases construction with | argBase _ body =>
      exact ih (formals.base _ x raw value) sizes dimCount dims (body (x := fun _ => .ok x))
  | @array ps k xs raw view rest ih =>
    cases construction with | argArray _ body =>
      have length : xs.size = env s.dimensions.size := by
        rw [dims,dimCount]
        have h := sizes_keep rest (sizes.push xs.size) (Array.getElem?_push_size (xs := sizes))
        simp only [Actuals.sizes, h, Option.getD_some]
      have child := ih (formals.array _ xs raw view length) (sizes.push xs.size)
        (by simp [parameterState, dimCount]) dims (body (.param s.dimensions.size))
      obtain ⟨S,src,dst,frame,derived,meaning,code⟩ := child
      refine ⟨S,src,dst,frame,derived,?_,code⟩
      change rest.apply (if h : xs.size = env s.dimensions.size then _ else _) = _
      rw [dite_eq_left length]
      simpa only [parameterState,Array.size_push] using meaning

end LeanGen.LLVM.Preservation
