import LeanGen.LLVM.KernelEntry

/-! Composition of the native builder and the small-step IR evaluator inside a kernel body. -/

set_option autoImplicit false
namespace LeanGen.LLVM.Preservation
open Lean.IR (FnBody VarId)

/-- A successful interval of the compiler, with the exact two instruction sequences it
appended to the body and to the prologue. -/
structure Span (s t : BuildState) where
  code : List BindingInstruction
  slots : List StackSlot
  state : BodyState s t
  instructions : t.instructions = s.instructions ∘ codePrefix code
  allocations : t.allocations = s.allocations ∘ allocationCode s.owner slots
  range (x : StackSlot) (h : x ∈ slots) : s.nextVar ≤ x.var.idx ∧ x.var.idx < t.nextVar ∧
    t.primitives[x.operator]? = some (.alloc x.element x.count)

/-- Instruction prefixes built before this interval can be cancelled, including when a
binder is instantiated with different source values at the same native register. -/
structure Based (s : BuildState) : Prop where
  instructions : ∃ seq, s.instructions = codePrefix seq
  allocations : ∃ slots, s.allocations = allocationCode s.owner slots

namespace Span
variable {s u t : BuildState}

theorem exists_of_state (st : BodyState s t) : Nonempty (Span s t) := by
  obtain ⟨code, c⟩ := st.code
  obtain ⟨slots, a, _, range⟩ := st.reserved
  exact ⟨⟨code, slots, st, c, a, range⟩⟩

def nil (s : BuildState) : Span s s :=
  ⟨[], [], .refl _, rfl, rfl, by simp⟩

def append (a : Span s u) (b : Span u t) : Span s t where
  code := a.code ++ b.code
  slots := a.slots ++ b.slots
  state := a.state.trans b.state
  instructions := funext fun k => by rw [b.instructions,a.instructions]; simp [Function.comp_def,codePrefix_append]
  allocations := funext fun k => by
    rw [b.allocations,a.allocations,a.state.owner]; simp [Function.comp_def,allocationCode_append]
  range x hx := by
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨lo, hi, op⟩ := a.range x hx
      exact ⟨lo, Nat.lt_of_lt_of_le hi b.state.vars, b.state.primitive op⟩
    · obtain ⟨lo, hi, op⟩ := b.range x hx
      exact ⟨Nat.le_trans a.state.vars lo, hi, op⟩

theorem based (a : Span s t) (h : Based s) : Based t := by
  obtain ⟨⟨old, body⟩, ⟨slots, entry⟩⟩ := h
  exact ⟨⟨old++a.code, funext fun k => by rw [a.instructions,body]; exact (codePrefix_append ..).symm⟩,
    ⟨slots++a.slots, funext fun k => by rw [a.allocations, entry, a.state.owner]; exact (allocationCode_append ..).symm⟩⟩

private theorem eq_code (a b : List BindingInstruction)
    (h : codePrefix a (.ret .erased) = codePrefix b (.ret .erased)) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons x _ => cases x <;> cases h
  | cons x xs ih =>
    cases b with
    | nil => cases x <;> cases h
    | cons y ys =>
      cases x <;> cases y <;> simp only [codePrefix, List.foldr_cons, BindingInstruction.fill,
        FnBody.vdecl.injEq, FnBody.jdecl.injEq, reduceCtorEq] at h
      all_goals first | contradiction | (rcases h with ⟨rfl,rfl,rfl,h⟩; rw [ih _ h]) |
        (rcases h with ⟨rfl,rfl,h,rfl⟩; rw [ih _ h])

private theorem allocation_injective (owner : Lean.Name) (slots : List StackSlot) {a b : FnBody}
    (h : allocationCode owner slots a = allocationCode owner slots b) : a = b := by
  induction slots with
  | nil => exact h
  | cons x xs ih => apply ih; injection h

private theorem eq_slots (owner : Lean.Name) (table : Array Prim) (a b : List StackSlot)
    (ha : ∀ s ∈ a, table[s.operator]? = some (.alloc s.element s.count))
    (hb : ∀ s ∈ b, table[s.operator]? = some (.alloc s.element s.count))
    (h : allocationCode owner a (.ret .erased) = allocationCode owner b (.ret .erased)) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> cases h <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => cases h
    | cons y ys =>
      change FnBody.vdecl _ _ _ _ = FnBody.vdecl _ _ _ _ at h
      obtain ⟨v, _, names, rest⟩ := FnBody.vdecl.inj h
      have op : x.operator = y.operator := (Lean.Name.num.inj (Lean.IR.Expr.fap.inj names).1).2
      have same := ha x (List.mem_cons_self ..)
      rw [op, hb _ (List.mem_cons_self ..)] at same
      obtain ⟨elem, count⟩ := Prim.alloc.inj (Option.some.inj same)
      have head : x = y := by cases x; cases y; cases v; cases op; cases elem; cases count; rfl
      rw [head, ih ys (fun s hs => ha s (List.mem_cons_of_mem _ hs))
        (fun s hs => hb s (List.mem_cons_of_mem _ hs)) rest]

/-- The compiler determines both sequences uniquely before execution, even when a loop
body is visited many times with different source values. -/
theorem unique (base : Based s) (a b : Span s t) : a = b := by
  obtain ⟨⟨left, hl⟩, ⟨front, hf⟩⟩ := base
  have c := congrFun (a.instructions.symm.trans b.instructions) (.ret .erased)
  rw [hl] at c
  have code := eq_code a.code b.code (codePrefix_injective left c)
  have e := congrFun (a.allocations.symm.trans b.allocations) (.ret .erased)
  rw [hf] at e
  have slots := eq_slots s.owner t.primitives a.slots b.slots
    (fun x hx => (a.range x hx).2.2) (fun x hx => (b.range x hx).2.2) (allocation_injective s.owner front e)
  cases a; cases b; cases code; cases slots; rfl

end Span

def instructionFits (w : SizeWidth) (f : Function) : BindingInstruction → Prop
  | .bindVar _ t e => WidthsOK w f t e
  | .joinPoint _ _ branch => WidthsChecked w f branch

theorem widths_prefix_iff (w : SizeWidth) (f : Function) (code : List BindingInstruction) (k : FnBody) :
    WidthsChecked w f (codePrefix code k) ↔ (∀ instr ∈ code, instructionFits w f instr) ∧ WidthsChecked w f k := by
  induction code with
  | nil => simp [codePrefix]
  | cons instr code ih =>
    have step {tail : FnBody} : WidthsChecked w f (instr.fill tail) ↔ instructionFits w f instr ∧ WidthsChecked w f tail := by
      cases instr with
      | bindVar => exact ⟨fun h => by cases h with | vdecl a b => exact ⟨a,b⟩, fun ⟨a,b⟩ => .vdecl a b⟩
      | joinPoint => exact ⟨fun h => by cases h with | jdecl a b => exact ⟨b,a⟩, fun ⟨b,a⟩ => .jdecl a b⟩
    change WidthsChecked _ _ (instr.fill (codePrefix code k)) ↔ _
    simp only [step, ih, List.forall_mem_cons, and_assoc]

/-- Run-time context shared by every fragment of one invocation. -/
structure Machine where
  width : SizeWidth
  program : Program
  stack : Eval.Stack
  layout : FrameShape
  slots : List StackSlot
  caller : Eval.Memory
  ordered : slots.Pairwise (fun a b => a.var.idx < b.var.idx)

/-- Which static assumptions of a larger function are needed by a span. Every reserved
register in its fresh interval corresponds to an allocation introduced by that span. -/
structure Installed {s t : BuildState} (M : Machine) (c : Span s t) : Prop where
  owner : M.layout.function.decl.name = s.owner
  vars : t.nextVar ≤ M.layout.registers
  joins : t.nextJoin ≤ M.layout.joins
  table {i : Nat} {op : Prim} : t.primitives[i]? = some op → M.layout.function.primitives[i]? = some op
  widths : ∀ instr ∈ c.code, instructionFits M.width M.layout.function instr
  contains : ∀ slot ∈ c.slots, slot ∈ M.slots
  reserved : ∀ slot ∈ M.slots, s.nextVar ≤ slot.var.idx → slot.var.idx < t.nextVar → slot ∈ c.slots

theorem Installed.split {M : Machine} {s u t : BuildState} {a : Span s u} {b : Span u t}
    (h : Installed M (a.append b)) : Installed M a ∧ Installed M b := by
  have subA (x : StackSlot) (hx : x ∈ a.slots) : x ∈ a.slots ++ b.slots := List.mem_append_left b.slots hx
  have subB (x : StackSlot) (hx : x ∈ b.slots) : x ∈ a.slots ++ b.slots := List.mem_append_right a.slots hx
  refine ⟨⟨h.owner, Nat.le_trans b.state.vars h.vars, Nat.le_trans b.state.joins h.joins,
    fun op => h.table (b.state.primitive op), fun i hi => h.widths _ (List.mem_append_left _ hi),
    fun x hx => h.contains x (subA x hx), ?_⟩,
    ⟨h.owner.trans a.state.owner.symm, h.vars,h.joins,h.table,fun i hi => h.widths _ (List.mem_append_right _ hi),
      fun x hx => h.contains x (subB x hx), ?_⟩⟩
  · intro x hx lo hi
    rcases List.mem_append.mp (h.reserved x hx lo (Nat.lt_of_lt_of_le hi b.state.vars)) with left | right
    · exact left
    · exact (Nat.not_le_of_lt hi (b.range x right).1).elim
  · intro x hx lo hi
    rcases List.mem_append.mp (h.reserved x hx (Nat.le_trans a.state.vars lo) hi) with left | right
    · exact (Nat.not_le_of_lt (a.range x left).2.1 lo).elim
    · exact right

/-- The prologue's addresses are live throughout the frame. A local may be mutated or
reinitialized while its allocation identity, type, and extent remain fixed. -/
structure Resident (M : Machine) (regs : Eval.Registers) (mem : Eval.Memory) : Prop where
  caller : CallerPrefix M.caller mem
  address (i : Nat) (hi : i < M.slots.length) :
    regs[M.slots[i].var.idx]? = some (some (.ptr (M.caller.size+i) 0))
  allocated (i : Nat) (hi : i < M.slots.length) : ∃ b,
    mem[M.caller.size+i]? = some b ∧ b.element = M.slots[i].element ∧
    b.cells.size = M.slots[i].count ∧ b.writable = true ∧ b.element.allocationFits M.width b.cells.size = true

theorem Resident.assign {M : Machine} {regs : Eval.Registers} {mem : Eval.Memory} (h : Resident M regs mem)
    {i : Nat} (raw : Eval.Value) (room : i < regs.size) (free : ∀ s ∈ M.slots, i ≠ s.var.idx) :
    Resident M (regs.set i (some raw) room) mem := by
  refine ⟨h.caller, ?_, h.allocated⟩
  intro j hj
  simpa [free _ (List.getElem_mem hj)] using h.address j hj

theorem Resident.write {M : Machine} {regs : Eval.Registers} {m m' : Eval.Memory} {a : CellAddress} {n : Nat}
    (h : Resident M regs m) (changes : HeapUpdate m m' a n) (localId : M.caller.size ≤ a.allocation) :
    Resident M regs m' := by
  refine ⟨changes.caller h.caller localId, h.address, ?_⟩
  intro i hi
  obtain ⟨b, found, elem, size, mode, fits⟩ := h.allocated i hi
  obtain ⟨b', found', sameElem, sameSize, sameMode, _⟩ := changes.frame _ _ found
  exact ⟨b', found', sameElem.trans elem, sameSize.trans size, sameMode.trans mode, by rwa [sameElem, sameSize]⟩

abbrev Assertion := Machine → BuildState → Eval.Registers → Eval.Memory → Prop

/-- A source computation and its actual native builder action. A user of the rule supplies
any containing declaration, stack, continuation and live machine state. -/
structure Simulation {α β : Type} (src : Except Semantics.Fault α) (build : Build β)
    (pre : Assertion) (post : α → β → Assertion) : Prop where
  state : Build.BodyAction build
  execute {s t : BuildState} {v : β} (built : build.run s = .ok (v,t)) (base : Based s)
    (c : Span s t) (M : Machine) (ready : Installed M c) (f : Eval.Frame) (mem : Eval.Memory)
    (k : FnBody) (static : shape f = M.layout) (live : Resident M f.regs mem) (input : pre M s f.regs mem) :
    RunsTo M.width M.program M.stack ⟨{f with body := codePrefix c.code k},mem⟩ src (fun x out =>
      out.frame.body = k ∧ FrameScope s.nextVar s.nextJoin f out.frame ∧
      Resident M out.frame.regs out.memory ∧ post x v M t out.frame.regs out.memory)

namespace Simulation
variable {α β γ δ : Type} {P : Assertion} {Q : α → β → Assertion} {T : γ → δ → Assertion}
variable {src : Except Semantics.Fault α} {target : Build β}

theorem pure (x : α) (v : β) (h : ∀ M s regs mem, P M s regs mem → Q x v M s regs mem) :
    Simulation (.ok x) (pure v) P Q where
  state := .pure _
  execute := by
    intro s t v' ran base c M _ f m k _ live input
    cases ran
    rw [c.unique base (Span.nil s)]
    exact ⟨0,⟨{f with body := k},m⟩, Nat.zero_le _, fun _ => rfl, rfl,
      (FrameScope.refl f).movePC k, live, h _ _ _ _ input⟩

theorem split_bind {f : β → Build δ} {s t : BuildState} {d : δ}
    (h : (target >>= f).run s = .ok (d,t)) :
    ∃ b u, target.run s = .ok (b,u) ∧ (f b).run u = .ok (d,t) := by
  change (target.run s >>= _) = _ at h
  cases hb : target.run s with
  | error e => rw [hb] at h; cases h
  | ok pair => obtain ⟨b,u⟩ := pair; rw [hb] at h; exact ⟨b,u,rfl,h⟩

/-- Sequence builders that bind a compile-time operand and computations that bind a
run-time value. The second simulation receives both, even if a loop reuses its SSA operand. -/
theorem bind {next : α → Except Semantics.Fault γ} {emit : β → Build δ}
    (first : Simulation src target P Q) (body : ∀ v, Build.BodyAction (emit v))
    (second : ∀ x v, Simulation (next x) (emit v) (Q x v) T) :
    Simulation (src >>= next) (target >>= emit) P T where
  state := .bind first.state body
  execute := by
    intro s t v built base c M ready f m k static live input
    obtain ⟨b,u,one,two⟩ := split_bind built
    obtain ⟨left⟩ := Span.exists_of_state (first.state _ _ _ one)
    obtain ⟨right⟩ := Span.exists_of_state (body _ _ _ _ two)
    cases c.unique base (left.append right)
    obtain ⟨insideL,insideR⟩ := ready.split
    change RunsTo _ _ _ ⟨{f with body := codePrefix (left.code ++ right.code) k},m⟩ _ _
    rw [codePrefix_append]
    apply RunsTo.bind (first.execute one base left M insideL f m _ static live input)
    intro x mid facts
    obtain ⟨pc, kept, resident, intermediate⟩ := facts
    have tail := (second x b).execute two (left.based base) right M insideR mid.frame mid.memory k
      (kept.layout.trans static) resident intermediate
    have same : (⟨{mid.frame with body := codePrefix right.code k},mid.memory⟩ : Configuration) = mid := by rw [← pc]
    rw [same] at tail
    exact tail.post fun y out ⟨atK,scope,done',result⟩ =>
      ⟨atK, kept.trans (scope.restrict left.state.vars left.state.joins), done', result⟩

/-- Strengthen the incoming assertion and use the register frame rule to keep earlier
operands live in the outgoing assertion. -/
theorem consequence {P' : Assertion} {Q' : α → β → Assertion} (h : Simulation src target P Q)
    (before : ∀ M s f m, P' M s f m → P M s f m)
    (after : ∀ (M : Machine) (s t : BuildState) (f g : Eval.Frame) (m m' : Eval.Memory) x v,
      BodyState s t → FrameScope s.nextVar s.nextJoin f g → P' M s f.regs m →
      Q x v M t g.regs m' → Q' x v M t g.regs m') : Simulation src target P' Q' where
  state := h.state
  execute ran base c M ready f m k static live input :=
    (h.execute ran base c M ready f m k static live (before _ _ _ _ input)).post
      fun _ _ ⟨pc,scope,ok,result⟩ => ⟨pc,scope,ok,after _ _ _ _ _ _ _ _ _ c.state scope input result⟩

/-- A lexical allocation or an operand may be identified only at run time. Specialize the
proof at the current input while keeping the compiler action and its code fixed. -/
theorem exists_input {ι : Type} {each : ι → Assertion} (shape : Build.BodyAction target)
    (pick : ∀ M s regs m, P M s regs m → ∃ i, each i M s regs m)
    (cases' : ∀ i, Simulation src target (each i) Q) : Simulation src target P Q where
  state := shape
  execute ran base c M ready f m k static live input := by
    obtain ⟨i,h⟩ := pick _ _ _ _ input
    exact (cases' i).execute ran base c M ready f m k static live h

/-- Drop a lexical component of the source state on return. No target instruction is
required to project the source result. -/
theorem mapSource {α' : Type} {Q' : α' → β → Assertion} (fn : α → α') (h : Simulation src target P Q)
    (post : ∀ M s regs m x v, Q x v M s regs m → Q' (fn x) v M s regs m) :
    Simulation (src >>= fun x => Pure.pure (fn x)) target P Q' where
  state := h.state
  execute ran base c M ready f m k static live input := by
    have result := h.execute ran base c M ready f m k static live input
    cases how : src with
    | error err => rw [how] at result; cases err <;> exact result
    | ok x =>
      rw [how] at result
      obtain ⟨n,out,lo,steps,pc,scope,ok,good⟩ := result
      exact ⟨n,out,lo,steps,pc,scope,ok,post _ _ _ _ _ _ good⟩

end Simulation

/-- An operand produced by this point in the program, together with the property of its
raw word or address in the current heap. -/
def Operand (v : VarId) (G : Machine → Eval.Memory → Eval.Value → Prop) : Assertion :=
  fun M s regs mem => v.idx < s.nextVar ∧ ∃ raw, Eval.lookup regs (.var v) = .ok raw ∧ G M mem raw

/-- The state components observable by a free operand. Entering a captured branch
resets the instruction continuation while keeping dimensions and earlier registers. -/
structure OperandScope (s t : BuildState) : Prop where
  dims : t.dimensions = s.dimensions
  vars : s.nextVar ≤ t.nextVar

instance {s t : BuildState} : Coe (BodyState s t) (OperandScope s t) := ⟨fun h => ⟨h.dims,h.vars⟩⟩

/-- A frame assertion that uses only already issued registers and the same heap. -/
def Stable (P : Assertion) : Prop :=
  ∀ M s t (f g : Eval.Frame) mem, OperandScope s t → FrameScope s.nextVar s.nextJoin f g →
    P M s f.regs mem → P M t g.regs mem

theorem Stable.and {P Q : Assertion} (p : Stable P) (q : Stable Q) : Stable (fun M s r m => P M s r m ∧ Q M s r m) :=
  fun M s t f g m st scope ⟨a,b⟩ => ⟨p M s t f g m st scope a, q M s t f g m st scope b⟩

theorem Operand.stable (v : VarId) (G : Machine → Eval.Memory → Eval.Value → Prop) : Stable (Operand v G) := by
  intro M s t f g mem st scope h
  obtain ⟨lo, raw, got, val⟩ := h
  exact ⟨Nat.lt_of_lt_of_le lo st.vars, raw, by simpa only [Eval.lookup, scope.register v.idx lo] using got, val⟩

/-- Model an expression at an arbitrary initial heap. Every returning path leaves that
heap intact; a failed check can still abort. -/
def Reads {α β : Type} (src : Except Semantics.Fault α) (build : Build β) (P : Assertion)
    (Q : α → β → Assertion) : Prop :=
  ∀ initial : Eval.Memory, Simulation src build (fun M s r m => P M s r m ∧ m = initial)
    (fun x v M t r m => Q x v M t r m ∧ m = initial)

namespace Reads
variable {α β γ δ : Type} {P P' : Assertion} {Q Q' : α → β → Assertion} {T : γ → δ → Assertion}
variable {src : Except Semantics.Fault α} {target : Build β}

theorem state (h : Reads src target P Q) : Build.BodyAction target := (h #[]).state

theorem pure (x : α) (v : β) (h : ∀ M s regs m, P M s regs m → Q x v M s regs m) :
    Reads (.ok x) (pure v) P Q :=
  fun _ => .pure x v (fun _ _ _ _ ⟨input,same⟩ => ⟨h _ _ _ _ input,same⟩)

theorem consequence (h : Reads src target P Q) (before : ∀ M s r m, P' M s r m → P M s r m)
    (after : ∀ M s r m x v, Q x v M s r m → Q' x v M s r m) : Reads src target P' Q' :=
  fun mem => (h mem).consequence (fun _ _ _ _ ⟨input,same⟩ => ⟨before _ _ _ _ input,same⟩)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ ⟨result,same⟩ => ⟨after _ _ _ _ _ _ result,same⟩)

/-- A compile-time lookup selects an existing operand without issuing an instruction. -/
theorem existing (x : α) (build : Build β)
    (noCode : ∀ s v t, build.run s = .ok (v,t) → t = s)
    (value : ∀ M s v regs m, build.run s = .ok (v,s) → P M s regs m → Q x v M s regs m) :
    Reads (.ok x) build P Q := by
  intro initial
  refine ⟨fun s v t h => noCode s v t h ▸ BodyState.refl s, ?_⟩
  intro s t v built base c M ready f m k static live input
  cases noCode s v t built
  cases c.unique base (Span.nil s)
  exact ⟨0,⟨{f with body := k},m⟩,Nat.zero_le _,fun _ => rfl,rfl,(FrameScope.refl f).movePC k,live,
    value _ _ _ _ _ built input.1,input.2⟩

theorem post_ok {x : α} (h : Reads (.ok x) target P Q)
    (post : ∀ M s regs m v, Q x v M s regs m → Q' x v M s regs m) : Reads (.ok x) target P Q' := by
  intro initial
  refine ⟨h.state, ?_⟩
  intro s t v built base c M ready f m k static live input
  obtain ⟨cost,out,bound,steps,pc,scope,ok,result,same⟩ := (h initial).execute built base c M ready f m k static live input
  exact ⟨cost,out,bound,steps,pc,scope,ok,post _ _ _ _ _ result,same⟩

theorem frame (h : Reads src target P Q) (F : Assertion) (stable : Stable F) :
    Reads src target (fun M s r m => P M s r m ∧ F M s r m)
      (fun x v M s r m => Q x v M s r m ∧ F M s r m) := by
  intro initial
  apply (h initial).consequence (fun _ _ _ _ ⟨⟨input,_⟩,same⟩ => ⟨input,same⟩)
  intro M s t f g m m' x v st scope input result
  obtain ⟨⟨_,saved⟩, rfl⟩ := input
  obtain ⟨ok, rfl⟩ := result
  exact ⟨⟨ok, stable M s t f g _ st scope saved⟩, rfl⟩

theorem bind {next : α → Except Semantics.Fault γ} {emit : β → Build δ}
    (stable : Stable P) (first : Reads src target P Q) (body : ∀ v, Build.BodyAction (emit v))
    (second : ∀ x v, Reads (next x) (emit v) (fun M s r m => P M s r m ∧ Q x v M s r m) T) :
    Reads (src >>= next) (target >>= emit) P T := by
  intro initial
  apply Simulation.bind (Q := fun x v M t r m => (P M t r m ∧ Q x v M t r m) ∧ m = initial) _ body
    (fun x v => second x v initial)
  apply (first initial).consequence (fun _ _ _ _ h => h)
  intro M s t f g m m' x v st scope input result
  obtain ⟨p, rfl⟩ := input
  obtain ⟨ok, rfl⟩ := result
  exact ⟨⟨stable _ _ _ _ _ _ st scope p,ok⟩, rfl⟩

/-- Use a read-only computation as a statement operand and carry its incoming environment
over to the following instruction. -/
theorem toSimulation (h : Reads src target P Q) (stable : Stable P) :
    Simulation src target P (fun x v M t r m => P M t r m ∧ Q x v M t r m) where
  state := h.state
  execute ran base c M ready f m k static live input := by
    apply ((h m).execute ran base c M ready f m k static live ⟨input,rfl⟩).post
    intro x out facts
    obtain ⟨pc,scope,ok,result,mem⟩ := facts
    exact ⟨pc,scope,ok,mem ▸ stable _ _ _ _ _ _ c.state scope input,result⟩

/-- Evaluate two operands from left to right, retaining the first register while computing
the second. The last action may depend on both source values and both SSA operands. -/
theorem binary {a b c d e f : Type} {lhs : Except Semantics.Fault a} {rhs : Except Semantics.Fault b}
    {left : Build d} {right : Build e} {op : a → b → Except Semantics.Fault c} {emit : d → e → Build f}
    {P : Assertion} {L : a → d → Assertion} {R : b → e → Assertion} {S : c → f → Assertion}
    (keep : Stable P) (leftStable : ∀ x v, Stable (L x v))
    (l : Reads lhs left P L) (r : Reads rhs right P R)
    (build : ∀ v w, Build.BodyAction (emit v w))
    (finish : ∀ x v y w, Reads (op x y) (emit v w)
      (fun M s regs m => (P M s regs m ∧ L x v M s regs m) ∧ R y w M s regs m) S) :
    Reads (do let x ← lhs; let y ← rhs; op x y) (do let v ← left; let w ← right; emit v w) P S := by
  apply Reads.bind keep l (fun v => .bind r.state (build v))
  intro x v
  apply Reads.bind (keep.and (leftStable x v)) _ (build v) (finish x v)
  exact r.consequence (fun _ _ _ _ h => h.1) (fun _ _ _ _ _ _ h => h)

/-- Use two read-only operands before a heap-modifying instruction. The input state and
the first operand are available after computing the second, including on nested paths. -/
theorem binary_then {a b c d e f : Type} {lhs : Except Semantics.Fault a} {rhs : Except Semantics.Fault b}
    {left : Build d} {right : Build e} {op : a → b → Except Semantics.Fault c} {emit : d → e → Build f}
    {P : Assertion} {L : a → d → Assertion} {R : b → e → Assertion} {S : c → f → Assertion}
    (keep : Stable P) (leftStable : ∀ x v, Stable (L x v))
    (l : Reads lhs left P L) (r : Reads rhs right P R)
    (build : ∀ v w, Build.BodyAction (emit v w))
    (finish : ∀ x v y w, Simulation (op x y) (emit v w)
      (fun M s regs m => (P M s regs m ∧ L x v M s regs m) ∧ R y w M s regs m) S) :
    Simulation (do let x ← lhs; let y ← rhs; op x y) (do let v ← left; let w ← right; emit v w) P S := by
  apply Simulation.bind (l.toSimulation keep) (fun v => .bind r.state (build v))
  intro x v
  have second := r.consequence (P' := fun M s r m => P M s r m ∧ L x v M s r m)
    (fun _ _ _ _ h => h.1) (fun _ _ _ _ _ _ h => h)
  exact Simulation.bind (second.toSimulation (keep.and (leftStable x v))) (build v) (finish x v)

end Reads


private def literalState (s : BuildState) (ty : NativeType) (n : Nat) : BuildState :=
  {s with nextVar := s.nextVar+1, instructions := s.instructions ∘ FnBody.vdecl ⟨s.nextVar⟩ ty.ir (.lit (.num n))}

private def literalSpan (s : BuildState) (ty : NativeType) (n : Nat) : Span s (literalState s ty n) :=
  ⟨[.bindVar ⟨s.nextVar⟩ ty.ir (.lit (.num n))], [], Build.BodyAction.literal ty n s _ _ (by rfl'), rfl, rfl, by simp⟩

/-- A serialized literal executes in one instruction and the result fits its IR type on
the selected target. This applies to sizes whose width is target-dependent. -/
theorem Reads.literal {α : Type} (x : α) (ty : NativeType) (n : Nat) (P : Assertion) :
    Reads (.ok x) (Build.literal ty n) P (fun _ v => Operand v (fun M _ raw => raw = .word n ∧ literalFits M.width ty.ir n = true)) := by
  intro initial
  refine ⟨.literal _ _, ?_⟩
  intro s t v built base c M ready f m k static live input
  have reduced : (Build.literal ty n).run s = .ok (⟨s.nextVar⟩,literalState s ty n) := by rfl'
  rw [reduced] at built
  cases built
  cases c.unique base (literalSpan s ty n)
  have valid : literalFits M.width ty.ir n = true := ready.widths _ (List.mem_singleton_self _)
  have room : s.nextVar < f.regs.size := by
    have same := congrArg FrameShape.registers static
    change f.regs.size = M.layout.registers at same
    rw [same]
    exact ready.vars
  have free (slot : StackSlot) (hs : slot ∈ M.slots) : s.nextVar ≠ slot.var.idx := by
    rintro eq
    exact List.not_mem_nil (ready.reserved slot hs (Nat.le_of_eq eq) (eq ▸ Nat.lt_succ_self _))
  let out : Configuration := ⟨{f with body := k, regs := f.regs.set s.nextVar (some (.word n)) room},m⟩
  have step : Steps M.width M.program M.stack ⟨{f with body := codePrefix (literalSpan s ty n).code k},m⟩ out 1 :=
    fun _ => Eval.run_literal (f := {f with body := codePrefix (literalSpan s ty n).code k}) rfl valid room
  exact ⟨1,out,Nat.zero_le _,step,rfl,FrameScope.assign f room (Nat.le_refl _) _ k,live.assign _ room free,
    ⟨Nat.lt_succ_self _, .word n, by simp [out, Eval.lookup], rfl, valid⟩,input.2⟩

private def primInstr (s : BuildState) (op : Prim) (args : Array VarId) : BindingInstruction :=
  .bindVar ⟨s.nextVar⟩ op.result.ir (.fap (primName s.owner s.primitives.size) (args.map .var))

private def primState (s : BuildState) (op : Prim) (args : Array VarId) : BuildState :=
  {s with
    nextVar := s.nextVar+1
    primitives := s.primitives.push op
    instructions := s.instructions ∘ (primInstr s op args).fill}

private theorem prim_run (s : BuildState) (op : Prim) (args : Array VarId) (regular : ∀ t n, op ≠ .alloc t n) :
    (Build.primitive op args).run s = .ok (⟨s.nextVar⟩, primState s op args) := by
  cases op <;> first | rfl' | exact (regular _ _ rfl).elim

private def primSpan (s : BuildState) (op : Prim) (args : Array VarId) (reg : ∀ t n, op ≠ .alloc t n) :
    Span s (primState s op args) := ⟨[primInstr s op args], [],
      Build.BodyAction.primitive op args (fun t n h => (reg t n h).elim) s _ _ (prim_run s op args reg), rfl, rfl, by simp⟩

/-- Lift the actual primitive's heap effect to the instruction and its binding in the real
function's primitive table. Operands may be earlier registers, including loop parameters. -/
theorem Simulation.primitive {α : Type} (x : α) (op : Prim) (args : Array VarId) (P : Assertion)
    (Q : Machine → Eval.Memory → Eval.Value → Prop) (regular : ∀ t n, op ≠ .alloc t n)
    (effect : ∀ M s regs m, Resident M regs m → P M s regs m → ∃ values raw after,
      (args.map .var).mapM (Eval.lookup regs) = .ok values ∧
      (Eval.primitive M.width op values.toList).run m = .ok (raw,after) ∧ Resident M regs after ∧ Q M after raw) :
    Simulation (.ok x) (Build.primitive op args) P (fun _ v => Operand v Q) := by
  refine ⟨.primitive _ _ (fun t n h => (regular t n h).elim), ?_⟩
  intro s t v built base c M ready f m k static live input
  rw [prim_run s op args regular] at built
  cases built
  cases c.unique base (primSpan s op args regular)
  obtain ⟨values, raw, after, read, applyOp, live', good⟩ := effect M s f.regs m live input
  have same := congrArg FrameShape.function static
  change f.function = M.layout.function at same
  have table : f.function.primitives[s.primitives.size]? = some op := same ▸ ready.table Array.getElem?_push_size
  have room : s.nextVar < f.regs.size := by
    have n := congrArg FrameShape.registers static
    change f.regs.size = M.layout.registers at n
    rw [n]
    exact ready.vars
  have free (slot : StackSlot) (hs : slot ∈ M.slots) : s.nextVar ≠ slot.var.idx := by
    rintro eq
    exact List.not_mem_nil (ready.reserved slot hs (Nat.le_of_eq eq) (eq ▸ Nat.lt_succ_self _))
  let code := codePrefix (primSpan s op args regular).code k
  let out : Configuration := ⟨{f with body := k, regs := f.regs.set s.nextVar (some raw) room},after⟩
  have step : Steps M.width M.program M.stack ⟨{f with body := code},m⟩ out 1 := fun _ =>
    Eval.run_primitive (f := {f with body := code}) (x := ⟨s.nextVar⟩) (ty := op.result.ir)
      (i := s.primitives.size) (k := k) (by simp [code,primSpan,primInstr,codePrefix,
        BindingInstruction.fill, same, ready.owner]) table read applyOp room
  exact ⟨1,out,Nat.zero_le _,step,rfl,FrameScope.assign f room (Nat.le_refl _) raw k,live'.assign _ room free,
    Nat.lt_succ_self _,raw,by simp [out,Eval.lookup],good⟩

theorem Reads.primitive {α : Type} (x : α) (op : Prim) (args : Array VarId) (P : Assertion)
    (Q : Machine → Eval.Memory → Eval.Value → Prop) (regular : ∀ t n, op ≠ .alloc t n)
    (effect : ∀ M s regs m, Resident M regs m → P M s regs m → ∃ values raw,
      (args.map .var).mapM (Eval.lookup regs) = .ok values ∧
      (Eval.primitive M.width op values.toList).run m = .ok (raw,m) ∧ Q M m raw) :
    Reads (.ok x) (Build.primitive op args) P (fun _ v => Operand v Q) := by
  intro initial
  let R : Assertion := fun M s r m => P M s r m ∧ m = initial
  have run := Simulation.primitive x op args R (fun M m raw => Q M m raw ∧ m = initial) regular
    (fun M s regs m live ⟨input,same⟩ => by
      obtain ⟨vs, raw, lookup, acted, correct⟩ := effect M s regs m live input
      exact ⟨vs,raw,m,lookup,acted,live,correct,same⟩)
  apply run.consequence (fun _ _ _ _ h => h)
  intro _ _ _ _ _ _ _ _ _ _ _ _ h
  obtain ⟨lo,raw,lookup,q,same⟩ := h
  exact ⟨⟨lo,raw,lookup,q⟩,same⟩


/-- The allocation request contributes no instruction at its lexical site. Its SSA value
is the address already installed at entry, even on a later iteration of the same binder. -/
theorem Reads.reserve {α : Type} (x : α) (ty : NativeType) (count : Nat) (P : Assertion) (Q : α → VarId → Assertion)
    (post : ∀ M s regs m, Resident M regs m → P M s regs m →
      ∀ j (hj : j < M.slots.length), M.slots[j].var = ⟨s.nextVar⟩ →
      M.slots[j].element = ty → M.slots[j].count = count →
      ∀ finish, BodyState s finish → s.nextVar+1 = finish.nextVar → Q x ⟨s.nextVar⟩ M finish regs m) :
    Reads (.ok x) (Build.primitive (.alloc ty count) #[]) P Q := by
  intro initial
  refine ⟨.primitive _ _, ?_⟩
  intro s t v built base c M ready f m k static live input
  rw [build_stack_slot] at built
  cases built
  let slot : StackSlot := ⟨⟨s.nextVar⟩,s.primitives.size,ty,count⟩
  let finish : BuildState := {s with
    nextVar := s.nextVar+1
    primitives := s.primitives.push (.alloc ty count)
    allocations := s.allocations ∘ slot.instruction s.owner }
  let d : Span s finish := {
    code := []
    slots := [slot]
    state := Build.BodyAction.primitive (.alloc ty count) #[] (fun _ _ _ => rfl) s _ _ (by rfl')
    instructions := rfl
    allocations := rfl
    range := by
      intro v hv
      have same := List.mem_singleton.mp hv
      subst v
      exact ⟨Nat.le_refl _,Nat.lt_succ_self _,Array.getElem?_push_size⟩ }
  rw [c.unique base d] at ready ⊢
  have inside := ready.contains slot (List.mem_singleton_self _)
  obtain ⟨j,hj,atSlot⟩ := List.getElem_of_mem inside
  have result := post M s f.regs m live input.1 j hj (congrArg StackSlot.var atSlot)
    (congrArg StackSlot.element atSlot) (congrArg StackSlot.count atSlot) finish d.state rfl
  exact ⟨0,⟨{f with body := k},m⟩,Nat.zero_le _,fun _ => rfl,rfl,(FrameScope.refl f).movePC k,live,result,input.2⟩

end LeanGen.LLVM.Preservation
