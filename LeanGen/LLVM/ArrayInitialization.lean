import LeanGen.LLVM.InitializerPreservation

set_option autoImplicit false
namespace LeanGen.LLVM.Preservation
open Lean.IR (VarId Arg)
open Cde (Dim Region Ty)
private abbrev Src := Semantics.kernelOperations
private abbrev Dst := LLVMCde.kernelOperations

private def writeCell (ty : NativeType) (p v : VarId) (i : Nat) : Build Unit := do
  let addr ← Build.primitive (.offset ty) #[p,←Build.literal .size i]
  let _ ← Build.primitive (.store ty) #[addr,v]
  return ()

private def writeCells (ty : NativeType) (p : VarId) (start : Nat) : List VarId → Build Unit
  | [] => pure ()
  | v::vs => do writeCell ty p v start; writeCells ty p (start+1) vs

private theorem cells_list (ty : NativeType) (p : VarId) (vs : Array VarId) :
    LLVMCde.initializeCells ty p vs = writeCells ty p 0 vs.toList := by
  let step (pair : VarId × Nat) (_ : Unit) : Build (ForInStep Unit) := do
    let (v,i) := pair
    let addr ← Build.primitive (.offset ty) #[p,←Build.literal .size i]
    let _ ← Build.primitive (.store ty) #[addr,v]
    return .yield ()
  change ForIn.forIn vs.zipIdx () step = _
  rw [← Array.forIn_toList,Array.toList_zipIdx]
  generalize vs.toList = xs
  generalize 0 = i
  induction xs generalizing i with
  | nil => rfl
  | cons v xs ih =>
    rw [List.zipIdx_cons,List.forIn_cons]
    simp [step] at ih
    simp [step,writeCells,writeCell,bind_assoc,ih]

private theorem cellShape (ty : NativeType) (p v : VarId) (i : Nat) : Build.BodyAction (writeCell ty p v i) :=
  .bind (.literal _ _) fun _ => .bind (.primitive _ _) fun _ => .bind (.primitive _ _) fun _ => .pure _

private theorem cellsShape (ty : NativeType) (p : VarId) (i : Nat) (vs : List VarId) : Build.BodyAction (writeCells ty p i vs) := by
  induction vs generalizing i with
  | nil => exact .pure _
  | cons _ _ ih => exact .bind (cellShape _ _ _ _) fun _ => ih _

/-- The first cells already hold the original SSA operands. -/
private def Written {vs : Array VarId} (raw : Fin vs.size → Eval.Value) (id upto : Nat) (m : Eval.Memory) :=
  ∃ block, m[id]? = some block ∧ ∀ j : Fin vs.size, j.val < upto → block.cells[j.val]? = some (some (raw j))

private structure Filling {env : Dim.Env} (R : BodyRelation env) {σ : Region} (st : σ.denoteIn env) (places : Nat → Nat)
    {t : Ty} (x : t.denoteIn env) (vs : Array VarId) (id : Nat) (p : VarId) (raw : Fin vs.size → Eval.Value)
    (upto : Nat) (M : Machine) (s : BuildState) (regs : Eval.Registers) (m : Eval.Memory) : Prop where
  ctx : Environment R (depth σ) places st M s regs m
  flat : FlatOperands env (depth σ) places t x vs M s regs
  cell : LocalCell σ places (leafType t) vs.size id p M s regs
  read (i : Fin vs.size) : Eval.lookup regs (.var vs[i]) = .ok (raw i)
  written : Written (vs := vs) raw id upto m

variable {env : Dim.Env} {σ : Region} {t : Ty} {R : BodyRelation env}
variable {st : σ.denoteIn env} {places : Nat → Nat} {x : t.denoteIn env} {vs : Array VarId} {id : Nat}
  {p : VarId} {raw : Fin vs.size → Eval.Value}

private theorem Filling.frame {i j : Nat} {M s u m m'} {f g : Eval.Frame}
    (h : Filling R st places (t := t) x vs id p raw i M s f.regs m) (state : OperandScope s u)
    (scope : FrameScope s.nextVar s.nextJoin f g) (stack : StackRep env M.width places m' σ st) (done' : Written raw id j m') :
    Filling R st places x vs id p raw j M u g.regs m' := by
  have ctx := Environment.stable R (depth σ) places st M s u f g m state scope h.ctx
  exact ⟨{ctx with represented := stack},FlatOperands.stable _ _ _ _ _ M s u f g m state scope h.flat,
    ⟨Nat.lt_of_lt_of_le h.cell.bound state.vars,by simpa only [Eval.lookup,scope.register p.idx h.cell.bound] using h.cell.read,h.cell.fresh,h.cell.entry⟩,
    fun j => by simpa only [Eval.lookup,scope.register vs[j].idx (h.flat.ready j).1] using h.read j,done'⟩

private theorem Filling.stable (i : Nat) : Stable (Filling R st places (t := t) x vs id p raw i) :=
  fun _ _ _ _ _ _ state scope h => h.frame state scope h.ctx.represented h.written

private theorem LocalCell.block {M s regs m} (cell : LocalCell σ places (leafType t) vs.size id p M s regs)
    (live : Resident M regs m) : ∃ blk, m[id]? = some blk ∧ blk.element = leafType t ∧ blk.cells.size = vs.size ∧
       blk.writable = true ∧ blk.element.allocationFits M.width blk.cells.size = true ∧ M.caller.size ≤ id := by
  obtain ⟨j,hj,pos,_,ty,count⟩ := cell.entry
  obtain ⟨b,found,elem,size,mode,fit⟩ := live.allocated j hj
  exact ⟨b,pos ▸ found,elem.trans ty,size.trans count,mode,fit,by omega⟩

private theorem fillCell (i : Fin vs.size) :
    Simulation (.ok ()) (writeCell (leafType t) p vs[i] i.val) (Filling R st places (t := t) x vs id p raw i.val)
      (fun _ _ => Filling R st places x vs id p raw (i.val+1)) := by
  let P := Filling R st places (t := t) x vs id p raw i.val
  let ty := leafType t
  let G (M : Machine) (_ : Eval.Memory) (v : Eval.Value) := v = .ptr id (i.val * (ty.width M.width / 8))
  have dest : Reads (.ok ()) (do Build.primitive (.offset ty) #[p,←Build.literal .size i.val]) P (fun _ v => Operand v G) := by
    apply Computes.thenReads (Filling.stable i.val) (Computes.literal .size i.val P)
    intro idx
    apply Reads.primitive _ _ _ _ _ (by intros _ _ h; cases h)
    intro M s regs m resident h
    obtain ⟨block,found,elem,len,mode,fit,_⟩ := h.1.cell.block resident
    have cover : Covers env M.width m ⟨id,0⟩ t := ⟨block,found,elem,by rw [len,h.1.flat.length,Nat.zero_add]; exact Nat.le_refl _,fit⟩
    have bound := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (ty.width M.width/8) (Nat.le_of_lt i.isLt))
      (show vs.size*(ty.width M.width/8) < 2^M.width.bits by simpa [h.1.flat.length,ty] using cover.byte_bounds.2)
    exact ⟨_,_,lookup_two h.1.cell.read (WordAt.read (x := fun _ => i.val) h.2),by
      change Except.ok (Eval.Value.ptr id ((0 + i.val * (ty.width M.width/8))%2^M.width.bits),m) = _
      rw [Nat.zero_add,Nat.mod_eq_of_lt bound],rfl⟩
  let emit (addr : VarId) := do let _ ← Build.primitive (.store ty) #[addr,vs[i]]; pure ()
  have body : writeCell ty p vs[i] i.val = ((do Build.primitive (.offset ty) #[p,←Build.literal .size i.val]) >>= emit) := by
    simp [writeCell,emit,bind_assoc]
  rw [body]
  apply Simulation.bind (next := fun _ => .ok ()) (dest.toSimulation (Filling.stable i.val)) (fun _ => .bind (.primitive _ _) fun _ => .pure _)
  intro _ addr
  let pre : Assertion := fun M s r m => P M s r m ∧ Operand addr G M s r m
  let post (M : Machine) (m : Eval.Memory) (_ : Eval.Value) := StackRep env M.width places m σ st ∧ Written raw id (i.val+1) m
  have store := Simulation.primitive () (.store ty) #[addr,vs[i]] pre post (by intros _ _ h; cases h)
    (fun M s regs m live ⟨h,_,ptr,atAddr,eq⟩ => by
      obtain ⟨b,found,element,len,mode,fit,privateId⟩ := h.cell.block live
      have within : i.val < b.cells.size := by rw [len]; exact i.isLt
      have bytes := fit
      rw [element] at bytes
      simp only [NativeType.allocationFits,Bool.and_eq_true,bne_iff_ne] at bytes
      have store := Eval.store_cell (w := M.width) found ((NativeType.sameStorage_iff ..).mpr (congrArg NativeType.ir element.symm))
        (Nat.pos_of_ne_zero bytes.1) within mode (raw i)
      let after := {b with cells := b.cells.set! i.val (some (raw i))}
      have update := update_one_cell (a := ⟨id,i.val⟩) found (raw i)
      refine ⟨_,.unit,_,lookup_two (eq ▸ atAddr) (h.read i),store,live.write update privateId,h.ctx.represented.frame update h.cell.fresh,
        after,by simp [after,Array.set!, (Array.getElem?_eq_some_iff.mp found).1],?_⟩
      intro j lt
      obtain ⟨prev,prior,copied⟩ := h.written
      rw [found] at prior; cases prior
      by_cases last : i.val = j.val
      · cases Fin.ext last
        simp [after,Array.set!,within]
      · have early : j.val < i.val := by omega
        simpa [after,Array.set!,within,last] using copied j early)
  have next := store.consequence (P' := pre) (Q' := fun _ _ => Filling R st places (t := t) x vs id p raw (i.val+1))
    (fun _ _ _ _ h => h) (by
      intro M s u f g m m' _ _ state scope input written
      obtain ⟨_,_,_,stack,done'⟩ := written
      exact input.1.frame state scope stack done')
  exact Simulation.bind (next := fun _ => .ok ()) (emit := fun _ => pure ()) next (fun _ => .pure _)
    (fun _ _ => Simulation.pure () () (fun _ _ _ _ h => h))

private theorem fillRemaining (todo : List VarId) (i : Nat) (len : i+todo.length = vs.size)
    (indices : ∀ j (hj : j < todo.length), todo[j] = vs[i+j]'(by omega)) :
    Simulation (.ok ()) (writeCells (leafType t) p i todo) (Filling R st places (t := t) x vs id p raw i)
      (fun _ _ => Filling R st places x vs id p raw vs.size) := by
  induction todo generalizing i with
  | nil =>
    have eq : i = vs.size := by simpa using len
    subst i
    exact Simulation.pure () () (fun _ _ _ _ h => h)
  | cons v rest ih =>
    have count : i+(rest.length+1) = vs.size := len
    have inside : i < vs.size := by omega
    let j : Fin vs.size := ⟨i,inside⟩
    have var : v = vs[j] := by simpa [j,Fin.getElem_fin] using indices 0 (Nat.zero_lt_succ _)
    have one := fillCell (R := R) (st := st) (places := places) (x := x) (t := t) (p := p) (id := id) (raw := raw) j
    rw [← var] at one
    exact Simulation.bind (next := fun _ => .ok ()) one (fun _ => cellsShape _ _ _ _) (fun _ _ =>
      ih (i+1) (by omega) (fun k hk => by
        have got := indices (k+1) (Nat.succ_lt_succ hk)
        simpa [Nat.add_assoc,Nat.add_comm 1 k] using got))

private theorem installArray [alive : Cde.Live σ t] (x : t.denoteIn env) (vs : Array VarId) (id : Nat) (p : VarId) :
    let P : Assertion := fun M s r m =>
      (Environment R (depth σ) places st M s r m ∧ FlatOperands env (depth σ) places t x vs M s r) ∧
      LocalCell σ places (leafType t) vs.size id p M s r
    let inner := R.bind (σ := .local t σ) (t := .ptr t (.local t σ)) (fun _ => .ok Cde.Location.fst) (LLVMCde.register p)
    Simulation (.ok ()) (LLVMCde.initializeCells (leafType t) p vs) P
      (fun _ _ => Environment inner (depth σ+1) (enterSlot places σ id) (σ := .local t σ) (x,st)) := by
  intro P inner
  rw [cells_list]
  let values (raw : Fin vs.size → Eval.Value) : Assertion := fun M s regs m =>
    P M s regs m ∧ ∀ j : Fin vs.size, Eval.lookup regs (.var vs[j]) = .ok (raw j)
  apply Simulation.exists_input (each := values) (cellsShape _ _ _ _) (fun M s regs m h =>
    ⟨fun j => Classical.choose (h.1.2.ready j).2,h,fun j => Classical.choose_spec (h.1.2.ready j).2⟩)
  intro raw
  have filled := fillRemaining (R := R) (st := st) (places := places) (t := t) (x := x) (id := id) (p := p) (raw := raw)
    vs.toList 0 (by simp) (fun _ _ => by simp)
  -- The prologue supplies the block even on a repeated visit to this initializer.
  refine ⟨filled.state,?_⟩
  intro s u arg built base piece M inside f m k static res pre
  obtain ⟨⟨⟨ctx,flat⟩,cell⟩,read⟩ := pre
  obtain ⟨first,found,_,_,_,_,_⟩ := cell.block res
  have initial : Filling R st places (t := t) x vs id p raw 0 M s f.regs m :=
    ⟨ctx,flat,cell,read,first,found,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  apply (filled.execute built base piece M inside f m k static res initial).post
  rintro _ out ⟨pc,scope,live,h⟩
  obtain ⟨block,found,typed,len,mode,fit,_⟩ := h.cell.block live
  obtain ⟨stored,eq,copied⟩ := h.written
  rw [found] at eq; cases eq
  let next := enterSlot places σ id
  have outer (i : Nat) (lt : i < depth σ) : next i = places i := enterSlot_outer lt
  have storage := h.flat.storage next outer block 0 (fun j => ⟨raw j,h.read j,by simpa using copied j j.isLt⟩)
  have old := h.ctx.represented.congr_slots (g := next) h.ctx.live (fun i hi => (outer i hi).symm)
  have added : StackRep env M.width next out.memory (.local t σ) (x,st) := by
    refine ⟨old,?_⟩
    change ObjectRep env M.width next out.memory ⟨next (depth σ),0⟩ t x
    rw [show next (depth σ) = id by simp [next,enterSlot]]
    exact ⟨⟨block,found,typed,by simp [len,h.flat.length],fit⟩,block,found,storage⟩
  exact ⟨pc,scope,live,h.ctx.extend h.cell added⟩

theorem Statement.newArray {n : Nat} {u : Ty} [NeZero n] [Cde.IsBase t] [Cde.Live σ t] [lu : Cde.Live σ u]
    {a : Cde.Initializer ((Src env).Exp σ) (.array (.fixed n) t)} {b : Cde.Initializer (Dst.Exp σ) (.array (.fixed n) t)}
    {f : (Src env).Exp (.local (.array (.fixed n) t) σ) (.ptr (.array (.fixed n) t) (.local (.array (.fixed n) t) σ)) →
      (Src env).Stm (.local (.array (.fixed n) t) σ) u} {g : Dst.Exp (.local (.array (.fixed n) t) σ) (.ptr (.array (.fixed n) t) (.local (.array (.fixed n) t) σ)) →
      Dst.Stm (.local (.array (.fixed n) t) σ) u}
    (init : Initializer R a b)
    (body : ∀ q : VarId, Statement
      (R.bind (σ := .local (.array (.fixed n) t) σ) (t := .ptr (.array (.fixed n) t) (.local (.array (.fixed n) t) σ))
        (fun _ => .ok Cde.Location.fst) (LLVMCde.register q)) (f (fun _ => .ok Cde.Location.fst)) (g (LLVMCde.register q))) :
    Statement R ((Src env).newArray a f) (Dst.newArray b g) := by
  let ty := Ty.array (.fixed n) t
  let code (q : VarId) := LLVMCde.statementAction (g (LLVMCde.register q))
  have writeShape (vs : Array VarId) (q : VarId) : Build.BodyAction (LLVMCde.initializeCells (leafType ty) q vs) := by
    rw [cells_list]; exact cellsShape _ _ _ _
  let enter (vs : Array VarId) (q : VarId) := LLVMCde.initializeCells (leafType ty) q vs >>= fun _ => code q
  have shape (vs : Array VarId) (q : VarId) : Build.BodyAction (enter vs q) := .bind (writeShape vs q) fun _ => (body q).state
  have reserve (vs : Array VarId) := Build.BodyAction.bind (Build.BodyAction.primitive (.alloc (leafType ty) vs.size) #[]) (shape vs)
  refine ⟨.bind init.state reserve,fun places st => ?_⟩
  apply Simulation.bind ((init.reads (depth σ) places st).toSimulation (Environment.stable R _ _ _)) reserve
  intro x vs
  let P : Assertion := fun M s r m => Environment R (depth σ) places st M s r m ∧ FlatOperands env (depth σ) places ty x vs M s r
  have allocate := reserve_local (R := R) (st := st) (P := P) places (leafType ty) vs.size (fun _ _ _ _ h => h.1)
  apply Simulation.bind (src := (.ok () : Except Semantics.Fault Unit))
    (next := fun _ => do let (y,_,s') ← f (fun _ => .ok Cde.Location.fst) (x,st); pure (y,s'))
    (allocate.toSimulation ((Environment.stable R (depth σ) places st).and (FlatOperands.stable _ _ _ _ _))) (shape vs)
  intro _ q
  let pre (id : Nat) : Assertion := fun M s regs m => P M s regs m ∧ LocalCell σ places (leafType ty) vs.size id q M s regs
  apply Simulation.exists_input (each := pre) (shape vs q) (fun _ _ _ _ ⟨valid,id,cell⟩ => ⟨id,valid,cell⟩)
  intro id
  have write := installArray (R := R) (st := st) (places := places) (t := ty) x vs id q
  have run := Simulation.bind (next := fun _ => f (fun _ => .ok Cde.Location.fst) (x,st)) write
    (fun _ => (body q).state) (fun _ _ => (body q).runs (enterSlot places σ id) (x,st))
  let project : u.denoteIn env × (ty.denoteIn env × σ.denoteIn env) → u.denoteIn env × σ.denoteIn env :=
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
