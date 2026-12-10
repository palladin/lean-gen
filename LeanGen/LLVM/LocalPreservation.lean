import LeanGen.LLVM.ExpressionPreservation

set_option autoImplicit false
namespace LeanGen.LLVM.Preservation
open Cde (Dim Region Ty)
open Lean.IR (VarId Arg)
variable {env : Dim.Env} {σ r : Region} {t : Ty} {R : BodyRelation env}

/-- The address operand covers the object's stored source value, at every placement of
future local cells. It applies to a whole scalar, a pointer cell, or an array row. -/
def ObjectValue (env : Dim.Env) (level : Nat) (slots : Nat → Nat) (t : Ty) (x : t.denoteIn env)
    (M : Machine) (m : Eval.Memory) (raw : Eval.Value) : Prop :=
  ∀ placement, (∀ i, i < level → placement i = slots i) →
    ∃ a : CellAddress, raw = a.pointer M.width t ∧ ObjectRep env M.width placement m a t x

private theorem Environment.object {n : Nat} {slots : Nat → Nat} {st : σ.denoteIn env} {M s regs m}
    (ctx : Environment R n slots st M s regs m) (home : Cde.Suffix r σ)
    (loc : Cde.Location (r.denoteIn env) (t.denoteIn env)) {raw : Eval.Value}
    (rep : ValueRep env n slots (.ptr t r) loc M m raw) :
    ObjectValue env n slots t ((home.location (types := .ofEnv env) loc).get st) M m raw := by
  intro place same
  obtain ⟨p, hx, hr⟩ := rep place same
  have stack := ctx.represented.congr_slots ctx.live (fun i hi => (same i (Nat.lt_of_lt_of_le hi ctx.depth_le)).symm)
  exact ⟨(p.lift home).address place, by rwa [p.lift_address], by
    rw [hx, ← p.lift_location]; exact (p.lift home).object st stack⟩

private theorem read_leaf {n : Nat} {slots : Nat → Nat} {t : Ty} [hv : Cde.ByValue t] (x : t.denoteIn env)
    (p : VarId) (P : Assertion)
    (input : ∀ M s regs m, P M s regs m → Operand p (ObjectValue env n slots t x) M s regs m) :
    Reads (.ok x) (LLVMCde.read t p) P (Holds n slots t) := by
  have emit : LLVMCde.read t p = Build.primitive (.load (nativeType t)) #[p] := by cases hv <;> rfl
  rw [emit]
  apply Reads.post_ok (Q := fun _ id => Operand id (ValueRep env n slots t x)) _ (fun _ _ _ _ _ h => h)
  apply Reads.primitive _ _ _ _ _ (by intros _ _ h; cases h)
  intro M s regs m _ h
  obtain ⟨_,ptr,read,obj⟩ := input M s regs m h
  have loadAt (place : Nat → Nat) (agreement : ∀ i, i < n → place i = slots i) :
      ∃ raw, (Eval.primitive M.width (.load (nativeType t)) [ptr]).run m = .ok (raw,m) ∧ LeafRep env M.width place t x raw := by
    obtain ⟨a,rfl,cover,blk,found,stored⟩ := obj place agreement
    exact read_stored cover found stored
  obtain ⟨raw,effect,_⟩ := loadAt slots (fun _ _ => rfl)
  refine ⟨#[ptr],raw,lookup_one read,effect,?_⟩
  intro place agree
  obtain ⟨raw',other,val⟩ := loadAt place agree
  rw [effect] at other
  cases other
  cases hv <;> exact val

theorem read_object {n : Nat} {slots : Nat → Nat} (t : Ty) (x : t.denoteIn env) (p : VarId) (P : Assertion)
    (input : ∀ M s regs m, P M s regs m → Operand p (ObjectValue env n slots t x) M s regs m) :
    Reads (.ok x) (LLVMCde.read t p) P (Holds n slots t) := by
  cases t with
  | scalar | bool | index | fin | ptr => exact read_leaf x p P input
  | array => exact Reads.pure x p input
  | unit =>
    apply Reads.post_ok (Q := fun _ id => Operand id (ValueRep env n slots .unit x)) _ (fun _ _ _ _ _ h => h)
    apply Reads.primitive _ _ _ _ _ (by intros _ _ h; cases h)
    intro M s regs m _ h
    obtain ⟨_,_,_,obj⟩ := input M s regs m h
    obtain ⟨_,_,covers,_⟩ := obj slots fun _ _ => rfl
    have bad : 0 < 0 := by simpa only [leafType,nativeType,NativeType.width,Nat.zero_div] using covers.byte_bounds.1
    exact (Nat.not_lt_zero _ bad).elim

theorem Expression.borrow {a : (Semantics.kernelOperations env).Exp σ (.ptr t r)} {b : LLVMCde.kernelOperations.Exp σ (.ptr t r)}
    (path : Cde.Suffix r σ) (h : Expression R a b) :
    Expression R (@(Semantics.kernelOperations env).borrow σ t r path a) (@LLVMCde.kernelOperations.borrow σ t r path b) := by
  refine ⟨h.state, fun n slots st => ?_⟩
  have emitted : (LLVMCde.expressionAction b >>= fun v => pure v) = LLVMCde.expressionAction b := bind_pure _
  rw [show LLVMCde.expressionAction (@LLVMCde.kernelOperations.borrow σ t r path b) = LLVMCde.expressionAction b from rfl, ← emitted]
  apply Reads.bind (Environment.stable R n slots st) (h.reads n slots st) (fun _ => .pure _)
  intro x v
  apply Reads.pure _ v
  intro M s regs m h
  obtain ⟨_,lo,raw,read,valid⟩ := h
  refine ⟨lo,raw,read,fun place same => ?_⟩
  obtain ⟨p,loc,word⟩ := valid place same
  exact ⟨p.lift path, by rw [loc, p.lift_location], by rwa [p.lift_address]⟩

theorem Expression.load {a : (Semantics.kernelOperations env).Exp σ (.ptr t r)} {b : LLVMCde.kernelOperations.Exp σ (.ptr t r)}
    (path : Cde.Suffix r σ) (h : Expression R a b) :
    Expression R (@(Semantics.kernelOperations env).load σ t r path a) (@LLVMCde.kernelOperations.load σ t r path b) := by
  have shapes (p : VarId) : Build.BodyAction (LLVMCde.read t p) := by
    cases t <;> first | exact .pure _ | exact .primitive _ _
  refine ⟨.bind h.state shapes, fun n slots st => ?_⟩
  apply Reads.bind (Environment.stable R n slots st) (h.reads n slots st) shapes
  intro loc p
  apply read_object
  intro M s regs m h
  obtain ⟨ctx,bound,raw,read,rep⟩ := h
  exact ⟨bound,raw,read,ctx.object path loc rep⟩

theorem Statement.store [hv : Cde.ByValue t]
    {a : (Semantics.kernelOperations env).Exp σ (.ptr t r)} {b : LLVMCde.kernelOperations.Exp σ (.ptr t r)}
    {x : (Semantics.kernelOperations env).Exp σ t} {y : LLVMCde.kernelOperations.Exp σ t}
    (path : Cde.Suffix r σ) (lhs : Expression R a b) (rhs : Expression R x y) :
    Statement R (@(Semantics.kernelOperations env).store σ t r path hv a x) (@LLVMCde.kernelOperations.store σ t r path hv b y) := by
  let emit (p v : VarId) : Build Arg := do
    let _ ← Build.primitive (.store (nativeType t)) #[p,v]
    pure .erased
  have shapes (p v : VarId) : Build.BodyAction (emit p v) := .bind (.primitive _ _) fun _ => .pure _
  refine ⟨.bind lhs.state (fun p => .bind rhs.state (shapes p)), fun slots st => ?_⟩
  apply Reads.binary_then (Environment.stable R (depth σ) slots st) (fun _ v => Operand.stable v _)
    (lhs.reads (depth σ) slots st) (rhs.reads (depth σ) slots st) shapes
  intro loc p value v
  let next := (path.location (types := .ofEnv env) loc).set value st
  let P : Assertion := fun M s regs m =>
    (Environment R (depth σ) slots st M s regs m ∧ Holds (depth σ) slots (.ptr t r) loc p M s regs m) ∧
    Holds (depth σ) slots t value v M s regs m
  let G (M : Machine) (m : Eval.Memory) (_ : Eval.Value) := StackRep env M.width slots m σ next
  have effect := Simulation.primitive () (.store (nativeType t)) #[p,v] P G (by intros _ _ h; cases h)
    (fun M s regs m live ⟨⟨ctx, _, ptr,readP, locRep⟩,_,raw,readV,val⟩ => by
      obtain ⟨address,locEq,ptrEq⟩ := locRep slots fun _ _ => rfl
      let dest := address.lift path
      have ptrAt : ptr = (dest.address slots).pointer M.width t := by rwa [address.lift_address]
      have xRep : LeafRep env M.width slots t value raw := by cases hv <;> exact val slots (fun _ _ => rfl)
      obtain ⟨i,hi,atSlot⟩ := dest.slot slots
      obtain ⟨j,hj,placed,_⟩ := ctx.active i hi
      have id : (dest.address slots).allocation = M.caller.size+j := atSlot.trans placed
      obtain ⟨alloc,found,_,_,mode,_⟩ := live.allocated j hj
      have writable (b : Eval.Allocation) (atId : m[(dest.address slots).allocation]? = some b) : b.writable = true := by
        rw [id,found] at atId; cases atId; exact mode
      obtain ⟨m',write,changes,stack⟩ := dest.write ctx.distinct ctx.represented writable xRep
      refine ⟨#[ptr,raw],.unit,m',lookup_two readP readV,ptrAt ▸ write,live.write changes (by rw [id]; omega),?_⟩
      change StackRep env M.width slots m' σ ((path.location (types := .ofEnv env) loc).set value st)
      rw [locEq, ← address.lift_location]
      exact stack)
  have carry := effect.consequence (P' := P)
    (Q' := fun _ _ M finish regs m => Environment R (depth σ) slots next M finish regs m)
    (fun _ _ _ _ h => h) (by
      intro M s finish f g m m' _ _ state scope input result
      obtain ⟨_,_,_,stack⟩ := result
      exact input.1.1.transfer state scope stack)
  apply Simulation.bind (next := fun _ => .ok ((),next)) (emit := fun _ => pure Arg.erased) carry (fun _ => .pure _)
  intro _ _
  apply Simulation.pure ((),next) Arg.erased
  exact fun _ _ _ _ h => ⟨h,rfl⟩


/-- The prologue's register and physical block for a newly opened lexical cell. -/
structure LocalCell (σ : Region) (places : Nat → Nat) (ty : NativeType) (count : Nat)
    (id : Nat) (p : VarId) (M : Machine) (s : BuildState) (regs : Eval.Registers) : Prop where
  bound : p.idx < s.nextVar
  read : Eval.lookup regs (.var p) = .ok (.ptr id 0)
  fresh (i : Nat) (hi : i < depth σ) : places i ≠ id
  entry : ∃ (j : Nat) (hj : j < M.slots.length), id = M.caller.size+j ∧ M.slots[j].var = p ∧
    M.slots[j].element = ty ∧ M.slots[j].count = count

theorem LocalCell.frame {places : Nat → Nat} {ty count id p M s t} {f g : Eval.Frame}
    (c : LocalCell σ places ty count id p M s f.regs) (state : BodyState s t) (scope : FrameScope s.nextVar s.nextJoin f g) :
    LocalCell σ places ty count id p M t g.regs :=
  ⟨Nat.lt_of_lt_of_le c.bound state.vars, by simpa only [Eval.lookup,scope.register p.idx c.bound] using c.read,
    c.fresh,c.entry⟩

theorem reserve_local {st : σ.denoteIn env} {P : Assertion} (places : Nat → Nat) (ty : NativeType) (count : Nat)
    (ctx : ∀ M s regs m, P M s regs m → Environment R (depth σ) places st M s regs m) :
    Reads (.ok ()) (Build.primitive (.alloc ty count) #[]) P
      (fun _ p M s regs _ => ∃ id, LocalCell σ places ty count id p M s regs) := by
  apply Reads.reserve
  intro M s regs m live input j hj var element len finish state next
  have active := (ctx M s regs m input).active
  refine ⟨M.caller.size+j, by rw [← next]; exact Nat.lt_succ_self _, ?_, ?_, j,hj,rfl,var,element,len⟩
  · have read := live.address j hj
    rw [var] at read
    simp [Eval.lookup, read]
  · intro i hi same
    obtain ⟨other, ho, place, earlier⟩ := active i hi
    have eq : other = j := by omega
    subst other
    rw [var] at earlier
    exact (Nat.lt_irrefl _ earlier)

private theorem Captured.changePlacement {places next : Nat → Nat} {M : Machine} {m : Eval.Memory}
    {x : t.denoteIn env} {raw : Eval.Value} (alive : Cde.Live σ t)
    (value : Captured env M.width m places t x raw) (same : ∀ i, i < depth σ → places i = next i) :
    Captured env M.width m next t x raw := by
  cases t with
  | array n t =>
    obtain ⟨a,ptr,cover,b,found,stored⟩ := value
    exact ⟨a,ptr,cover,b,found,stored.congr_slots alive same⟩
  | _ => exact LeafRep.congr_slots (env := env) (x := x) (w := M.width) alive value same

theorem ResultRep.leave {places : Nat → Nat} {id : Nat} {u : Ty} {x : u.denoteIn env} {v : Arg}
    {M s regs m} (alive : Cde.Live σ u)
    (result : ResultRep (depth σ+1) (enterSlot places σ id) u x v M s regs m) :
    ResultRep (depth σ) places u x v M s regs m := by
  cases v with
  | erased => exact result
  | var v =>
    obtain ⟨bound,raw,read,valid⟩ := result
    refine ⟨bound,raw,read,fun place agree => ?_⟩
    let extended := enterSlot place σ id
    have outer (i : Nat) (hi : i < depth σ) : extended i = place i := enterSlot_outer hi
    apply Captured.changePlacement (M := M) alive _ outer
    apply valid extended
    intro i hi
    by_cases atNew : i = depth σ
    · simp [extended, enterSlot, atNew]
    · have low : i < depth σ := by omega
      exact (outer i low).trans ((agree i low).trans (enterSlot_outer low).symm)

theorem Environment.extend {places : Nat → Nat} {st : σ.denoteIn env} {x : t.denoteIn env} {M s regs m}
    {p : VarId} {id : Nat} {ty : NativeType} {count : Nat} [alive : Cde.Live σ t]
    (old : Environment R (depth σ) places st M s regs m)
    (cell : LocalCell σ places ty count id p M s regs)
    (stack : StackRep env M.width (enterSlot places σ id) m (.local t σ) (x,st)) :
    Environment (R.bind (σ := .local t σ) (t := .ptr t (.local t σ)) (fun _ => .ok Cde.Location.fst) (LLVMCde.register p))
      (depth σ+1) (enterSlot places σ id) (σ := .local t σ) (x,st) M s regs m := by
  obtain ⟨j,hj,pos,var,_,_⟩ := cell.entry
  refine ⟨(old.bindings.enter id).bind cell.bound cell.read ?_,old.symbols,old.dims,stack,⟨old.live,alive⟩,
    enterSlot_distinct old.distinct cell.fresh,Nat.le_refl _,?_⟩
  · intro place agree
    refine ⟨.here,rfl,?_⟩
    simp [LocationPath.address, CellAddress.pointer, agree (depth σ) (Nat.lt_succ_self _), enterSlot]
  · intro i hi
    change i < depth σ+1 at hi
    by_cases new : i = depth σ
    · exact ⟨j,hj,by simpa [enterSlot,new] using pos,var ▸ cell.bound⟩
    · have low : i < depth σ := by omega
      obtain ⟨k,hk,h,v⟩ := old.active i low
      exact ⟨k,hk,(enterSlot_outer low).trans h,v⟩

/-- Decide which reserved block the initializer uses from the actual prologue, write the
initial value to it, and establish the environment of the body with its live pointer. -/
private theorem initialize_local [hv : Cde.ByValue t] [Cde.Live σ t] (places : Nat → Nat) (st : σ.denoteIn env)
    (x : t.denoteIn env) (v p : VarId) (id : Nat) :
    let P : Assertion := fun M s regs m => (Environment R (depth σ) places st M s regs m ∧
      Holds (depth σ) places t x v M s regs m) ∧ LocalCell σ places (nativeType t) 1 id p M s regs
    let inner := R.bind (σ := .local t σ) (t := .ptr t (.local t σ)) (fun _ => .ok Cde.Location.fst) (LLVMCde.register p)
    Simulation (.ok ()) (Build.primitive (.store (nativeType t)) #[p,v]) P
      (fun _ _ => Environment inner (depth σ+1) (enterSlot places σ id) (σ := .local t σ) (x,st)) := by
  intro P inner
  let G (M : Machine) (m : Eval.Memory) (_ : Eval.Value) := StackRep env M.width (enterSlot places σ id) m (.local t σ) (x,st)
  have run := Simulation.primitive () (.store (nativeType t)) #[p,v] P G (by intros _ _ h; cases h)
    (fun M s regs m live ⟨⟨ctx, _,raw,read,val⟩,cell⟩ => by
      obtain ⟨j,hj,pos,_,elem,size⟩ := cell.entry
      obtain ⟨b,found,leaf,len,mode,fits⟩ := live.allocated j hj
      rw [← pos] at found
      have value : LeafRep env M.width places t x raw := by cases hv <;> exact val places (fun _ _ => rfl)
      obtain ⟨after,effect,update,stack,_,_⟩ := enter_local id found (leaf.trans elem)
        (by rw [len,size]; decide) fits mode ctx.distinct cell.fresh ctx.live ctx.represented value
      exact ⟨#[.ptr id 0,raw],.unit,after,lookup_two cell.read read,effect,live.write update (by simp [pos]),stack⟩)
  apply run.consequence (fun _ _ _ _ h => h)
  intro M s finish f g m m' _ _ state scope initial value
  obtain ⟨⟨ctx,_⟩,cell⟩ := initial
  obtain ⟨_,_,_,stack⟩ := value
  exact (ctx.transfer state scope (leave_local ctx.live stack)).extend (cell.frame state scope) stack

theorem Statement.newRef {u : Ty} [hv : Cde.ByValue t] [lt : Cde.Live σ t] [lu : Cde.Live σ u]
    {a : (Semantics.kernelOperations env).Exp σ t} {b : LLVMCde.kernelOperations.Exp σ t}
    {f : (Semantics.kernelOperations env).Exp (.local t σ) (.ptr t (.local t σ)) → (Semantics.kernelOperations env).Stm (.local t σ) u}
    {g : LLVMCde.kernelOperations.Exp (.local t σ) (.ptr t (.local t σ)) → LLVMCde.kernelOperations.Stm (.local t σ) u}
    (init : Expression R a b)
    (body : ∀ p : VarId, Statement
      (R.bind (σ := .local t σ) (t := .ptr t (.local t σ)) (fun _ => .ok Cde.Location.fst) (LLVMCde.register p))
      (f (fun _ => .ok Cde.Location.fst)) (g (LLVMCde.register p))) :
    Statement R ((Semantics.kernelOperations env).newRef a f) (LLVMCde.kernelOperations.newRef b g) := by
  let inner (p : VarId) := LLVMCde.statementAction (g (LLVMCde.register p))
  let enterBody (v p : VarId) := Build.primitive (.store (nativeType t)) #[p,v] >>= fun _ => inner p
  have shape (v p : VarId) : Build.BodyAction (enterBody v p) := .bind (.primitive _ _) fun _ => (body p).state
  have allocate (v : VarId) := Build.BodyAction.bind (Build.BodyAction.primitive (.alloc (nativeType t) 1) #[]) (shape v)
  refine ⟨.bind init.state allocate, fun places st => ?_⟩
  apply Simulation.bind ((init.reads (depth σ) places st).toSimulation (Environment.stable R (depth σ) places st)) allocate
  intro x v
  let P : Assertion := fun M s regs m => Environment R (depth σ) places st M s regs m ∧ Holds (depth σ) places t x v M s regs m
  have reserve := reserve_local (R := R) (st := st) (P := P) places (nativeType t) 1 (fun _ _ _ _ h => h.1)
  apply Simulation.bind (src := (.ok () : Except Semantics.Fault Unit))
    (next := fun _ => do let (y,_,s') ← f (fun _ => .ok Cde.Location.fst) (x,st); pure (y,s'))
    (reserve.toSimulation ((Environment.stable R (depth σ) places st).and (Operand.stable v _))) (shape v)
  intro _ p
  let Pre (id : Nat) : Assertion := fun M s regs m => P M s regs m ∧ LocalCell σ places (nativeType t) 1 id p M s regs
  apply Simulation.exists_input (each := Pre) (shape v p) (fun _ _ _ _ ⟨pre,id,cell⟩ => ⟨id,pre,cell⟩)
  intro id
  have write := initialize_local (R := R) places st x v p id
  have run := Simulation.bind (next := fun _ => f (fun _ => .ok Cde.Location.fst) (x,st)) write
    (fun _ => (body p).state) (fun _ _ => (body p).runs (enterSlot places σ id) (x,st))
  let project : u.denoteIn env × (t.denoteIn env × σ.denoteIn env) → u.denoteIn env × σ.denoteIn env :=
    fun (value,_,outer) => (value,outer)
  have exited := run.mapSource (Q' := fun (result : u.denoteIn env × σ.denoteIn env) arg M s regs m =>
    StackRep env M.width places m σ result.2 ∧ ResultRep (depth σ) places u result.1 arg M s regs m)
    project (by
      intro _ _ _ _ z arg h
      obtain ⟨val, localVal, parent⟩ := z
      exact ⟨leave_local h.1.live.1 h.1.represented, ResultRep.leave (env := env) (id := id) (x := val) lu h.2⟩)
  apply exited.consequence (fun _ _ _ _ h => h)
  intro M s finish f g m m' z arg state scope input result
  exact ⟨input.1.1.transfer state scope result.1,result.2⟩

end LeanGen.LLVM.Preservation
