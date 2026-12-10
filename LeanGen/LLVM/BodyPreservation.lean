import LeanGen.LLVM.Execution
import LeanGen.LLVM.ScalarPreservation
import LeanGen.LLVM.CallContract

/-! Operational interpretation of open Cde expressions and statements in their emitted IR. -/

set_option autoImplicit false
namespace LeanGen.LLVM.Preservation
open Cde (Dim Region Ty Scalar)
open Lean.IR (Arg VarId)

abbrev BodyRelation (env : Dim.Env) :=
  CdeTop.Operations.Relation (Semantics.kernelOperations env) LLVMCde.kernelOperations

/-- An argument or lexical binder lowers to a single existing register. -/
def RegisterBindings {env : Dim.Env} (R : BodyRelation env) : Prop :=
  ∀ {σ t a b}, R.exp σ t a b → ∃ id, LLVMCde.expressionAction b = pure id

/-- The compiler's dimension table contains the bounded sizes supplied by this call. -/
def Dimensions (env : Dim.Env) : Assertion := fun M s regs _ =>
  ∀ i v, s.dimensions[i]? = some v → v.idx < s.nextVar ∧
    Eval.lookup regs (.var v) = .ok (.word (env i)) ∧ env i < 2 ^ M.width.bits

theorem Dimensions.stable (env : Dim.Env) : Stable (Dimensions env) := by
  intro M s t f g m st scope old i v entry
  rw [st.dims] at entry
  obtain ⟨bound, read, width⟩ := old i v entry
  exact ⟨Nat.lt_of_lt_of_le bound st.vars, by simpa only [Eval.lookup, scope.register v.idx bound] using read, width⟩

/-- A source value remains represented if storage above its current lexical level is reused.
An array may refer to a live local allocation. -/
def ValueRep (env : Dim.Env) (level : Nat) (slots : Nat → Nat) (t : Ty) (x : t.denoteIn env)
    (M : Machine) (m : Eval.Memory) (raw : Eval.Value) : Prop :=
  ∀ placement, (∀ i, i < level → placement i = slots i) → Captured env M.width m placement t x raw

abbrev Holds {env : Dim.Env} (level : Nat) (slots : Nat → Nat) (t : Ty) (x : t.denoteIn env) (v : VarId) :=
  Operand v (ValueRep env level slots t x)

/-- A read of a caller buffer can always be justified against the current frame's heap. -/
private theorem Captured.inHeap {env : Dim.Env} {w : SizeWidth} {caller mem : Eval.Memory} {slots : Nat → Nat}
    (kept : CallerPrefix caller mem) {t : Ty} {x : t.denoteIn env} {raw : Eval.Value}
    (h : Captured env w caller slots t x raw) : Captured env w mem slots t x raw := by
  cases t with
  | array n t =>
    obtain ⟨a,addr,⟨b, found, leaf, len, fit⟩,b', cell, value⟩ := h
    have lift {b : Eval.Allocation} (got : caller[a.allocation]? = some b) : mem[a.allocation]? = some b := by
      obtain ⟨hi, atId⟩ := Array.getElem?_eq_some_iff.mp got
      rw [← atId]
      exact kept.stored _ hi
    exact ⟨a, addr, ⟨b, lift found, leaf, len, fit⟩, b', lift cell, value⟩
  | _ => exact h

/-- The open operands, dimension registers and live source stack for this program point.
Each active local was allocated at an earlier SSA register, so the next local is disjoint. -/
structure Environment {env : Dim.Env} (R : BodyRelation env) (level : Nat) (slots : Nat → Nat)
    {σ : Region} (st : σ.denoteIn env) (M : Machine) (s : BuildState) (regs : Eval.Registers) (m : Eval.Memory) : Prop where
  bindings : Bindings R M.width M.caller level slots s.nextVar regs
  symbols {ps r a b} : R.symbol ps r a b → Callee M.width M.program ps r a (LLVMCde.symbolFunction b)
  dims : Dimensions env M s regs m
  represented : StackRep env M.width slots m σ st
  live : LiveStack σ
  distinct : DistinctSlots slots σ
  depth_le : depth σ ≤ level
  active (i : Nat) (hi : i < depth σ) : ∃ (j : Nat) (hj : j < M.slots.length),
    slots i = M.caller.size+j ∧ M.slots[j].var.idx < s.nextVar

/-- The state invariant of a store or a local exit needs only the new source stack.
All enclosing register bindings, dimensions and lexical addresses survive the fragment. -/
theorem Environment.transfer {env : Dim.Env} {R : BodyRelation env} {n : Nat} {slots : Nat → Nat} {σ : Region}
    {st next : σ.denoteIn env} {M : Machine} {s t : BuildState} {f g : Eval.Frame} {m m' : Eval.Memory}
    (h : Environment R n slots st M s f.regs m) (state : BodyState s t) (scope : FrameScope s.nextVar s.nextJoin f g)
    (stack : StackRep env M.width slots m' σ next) : Environment R n slots next M t g.regs m' := by
  refine ⟨h.bindings.frame scope state.vars, h.symbols, Dimensions.stable env _ _ _ _ _ m state scope h.dims, stack,
    h.live, h.distinct, h.depth_le, ?_⟩
  intro i hi
  obtain ⟨j,hj,placed,bound⟩ := h.active i hi
  exact ⟨j,hj,placed,Nat.lt_of_lt_of_le bound state.vars⟩

theorem Environment.stable {env : Dim.Env} (R : BodyRelation env) (n : Nat) (slots : Nat → Nat) {σ : Region} (st : σ.denoteIn env) :
    Stable (Environment R n slots st) := by
  intro M s t f g m shape scope h
  refine ⟨h.bindings.frame scope shape.vars, h.symbols, Dimensions.stable env _ _ _ _ _ _ shape scope h.dims,
    h.represented,h.live,h.distinct,h.depth_le,?_⟩
  intro i hi
  obtain ⟨j,hj,addr,v⟩ := h.active i hi
  exact ⟨j,hj,addr,Nat.lt_of_lt_of_le v shape.vars⟩

/-- The register or erased command result delivered to a statement's continuation. -/
def ResultRep {env : Dim.Env} (level : Nat) (slots : Nat → Nat) (t : Ty) (x : t.denoteIn env) : Arg → Assertion
  | .var v => Holds level slots t x v
  | .erased => fun _ _ _ _ => t = .unit

structure Expression {env : Dim.Env} (R : BodyRelation env) {σ : Region} {t : Ty}
    (a : (Semantics.kernelOperations env).Exp σ t) (b : LLVMCde.kernelOperations.Exp σ t) : Prop where
  state : Build.BodyAction (LLVMCde.expressionAction b)
  reads (n : Nat) (slots : Nat → Nat) (st : σ.denoteIn env) :
    Reads (a st) (LLVMCde.expressionAction b) (Environment R n slots st) (Holds n slots t)

structure Statement {env : Dim.Env} (R : BodyRelation env) {σ : Region} {t : Ty}
    (a : (Semantics.kernelOperations env).Stm σ t) (b : LLVMCde.kernelOperations.Stm σ t) : Prop where
  state : Build.BodyAction (LLVMCde.statementAction b)
  runs (slots : Nat → Nat) (st : σ.denoteIn env) :
    Simulation (a st) (LLVMCde.statementAction b) (Environment R (depth σ) slots st) (fun result arg M s regs m =>
      Environment R (depth σ) slots result.2 M s regs m ∧ ResultRep (depth σ) slots t result.1 arg M s regs m)

variable {env : Dim.Env} {R : BodyRelation env} {σ : Region} {t u : Ty}

theorem Expression.bound {a : (Semantics.kernelOperations env).Exp σ t} {b : LLVMCde.kernelOperations.Exp σ t} (code : RegisterBindings R) (var : R.exp σ t a b) :
    Expression R a b := by
  obtain ⟨v,target⟩ := code var
  constructor
  · rw [target]; exact .pure _
  · intro n slots st m₀
    rw [target]
    refine ⟨.pure _, ?_⟩
    intro s finish id built base c M ready f mem k static live input
    cases built
    cases c.unique base (Span.nil s)
    obtain ⟨x,id,raw,src,reg,bound,read,cap⟩ := input.1.bindings _ _ _ _ var
    have eq := congrFun (reg.symm.trans target) s
    change Except.ok (id,s) = (Except.ok (v,s) : Except String _) at eq
    cases eq
    rw [src st]
    exact ⟨0,⟨{f with body := k},mem⟩,Nat.zero_le _,fun _ => rfl,rfl,(FrameScope.refl f).movePC k,live,
      ⟨bound,raw,read,fun place same => (cap place same).inHeap live.caller⟩,input.2⟩

theorem Statement.unit : Statement R ((Semantics.kernelOperations env).unit (σ := σ)) LLVMCde.kernelOperations.unit := by
  refine ⟨.pure _, fun slots st => ?_⟩
  apply Simulation.pure ((),st) Arg.erased
  exact fun _ _ _ _ h => ⟨h,rfl⟩

theorem Statement.ret [Cde.ByValue t] {a : (Semantics.kernelOperations env).Exp σ t} {b : LLVMCde.kernelOperations.Exp σ t} (e : Expression R a b) :
    Statement R ((Semantics.kernelOperations env).ret a) (LLVMCde.kernelOperations.ret b) := by
  refine ⟨.bind e.state (fun _ => .pure _), fun slots st => ?_⟩
  apply Simulation.bind ((e.reads (depth σ) slots st).toSimulation (Environment.stable R (depth σ) slots st))
    (fun _ => .pure _)
  intro x v
  apply Simulation.pure (x,st) (Arg.var v)
  exact fun _ _ _ _ h => h

theorem Statement.seq {a : (Semantics.kernelOperations env).Stm σ .unit} {b : LLVMCde.kernelOperations.Stm σ .unit} {x : (Semantics.kernelOperations env).Stm σ t} {y : LLVMCde.kernelOperations.Stm σ t}
    (first : Statement R a b) (tail : Statement R x y) : Statement R ((Semantics.kernelOperations env).seq a x) (LLVMCde.kernelOperations.seq b y) := by
  refine ⟨.bind first.state (fun _ => tail.state), fun slots st => ?_⟩
  exact Simulation.bind (first.runs slots st) (fun _ => tail.state) (fun (_, next) _ =>
    (tail.runs slots next).consequence (fun _ _ _ _ h => h.1) (fun _ _ _ _ _ _ _ _ _ _ _ _ h => h))

theorem Environment.bind {n : Nat} {slots : Nat → Nat} {M : Machine} {s : BuildState} {regs : Eval.Registers}
    {m : Eval.Memory} {st : σ.denoteIn env} {x : t.denoteIn env} {v : VarId} [hv : Cde.ByValue t]
    (h : Environment R n slots st M s regs m) (val : Holds n slots t x v M s regs m) :
    Environment (R.bind (σ := σ) (fun _ => .ok x) (LLVMCde.register v)) n slots st M s regs m := by
  obtain ⟨bound,raw,read,rep⟩ := val
  refine { h with bindings := h.bindings.bind bound read (fun place same => ?_) }
  cases hv <;> exact rep place same

theorem Environment.outer {n : Nat} {slots : Nat → Nat} {M : Machine} {s : BuildState} {regs : Eval.Registers}
    {m : Eval.Memory} {st : σ.denoteIn env} {r : Region} {a : (Semantics.kernelOperations env).Exp r t} {b : LLVMCde.kernelOperations.Exp r t}
    (h : Environment (R.bind a b) n slots st M s regs m) : Environment R n slots st M s regs m :=
  {h with bindings := fun _ _ _ _ var => h.bindings _ _ _ _ (.outer var)}

theorem Statement.letL [Cde.ByValue t] {a : (Semantics.kernelOperations env).Exp σ t} {b : LLVMCde.kernelOperations.Exp σ t}
    {f : (Semantics.kernelOperations env).Exp σ t → (Semantics.kernelOperations env).Stm σ u} {g : LLVMCde.kernelOperations.Exp σ t → LLVMCde.kernelOperations.Stm σ u} (value : Expression R a b)
    (body : ∀ (x : (Semantics.kernelOperations env).Exp σ t) (v : VarId), Statement (R.bind x (LLVMCde.register v)) (f x) (g (LLVMCde.register v))) :
    Statement R ((Semantics.kernelOperations env).letL a f) (LLVMCde.kernelOperations.letL b g) := by
  have shape (v : VarId) := (body a v).state
  refine ⟨.bind value.state shape, fun slots st => ?_⟩
  apply Simulation.bind ((value.reads (depth σ) slots st).toSimulation (Environment.stable R (depth σ) slots st)) shape
  intro x v
  apply ((body (fun _ => .ok x) v).runs slots st).consequence (fun _ _ _ _ h => h.1.bind h.2)
  exact fun _ _ _ _ _ _ _ _ _ _ _ _ h => ⟨h.1.outer,h.2⟩

end LeanGen.LLVM.Preservation
