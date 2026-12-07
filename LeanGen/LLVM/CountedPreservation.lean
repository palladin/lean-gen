import LeanGen.LLVM.LoopPreservation
import LeanGen.LLVM.WordExecution

set_option autoImplicit false
namespace LeanGen.LLVM.Preservation
open Lean.IR (FnBody VarId Arg)
open Cde (Region Dim Ty)
private abbrev Src := Semantics.kernelOperations
private abbrev Dst := LLVMCde.kernelOperations

private def countTest (i hi : VarId) := Build.primitive (.cmp .ult .size) #[i,hi]

private def countInstr (s : BuildState) (lo v next : VarId) (yes body : FnBody → FnBody) : BindingInstruction :=
  .joinPoint ⟨s.nextJoin⟩ #[] (.jdecl ⟨s.nextJoin+1⟩ #[⟨⟨s.nextVar⟩,false,.usize⟩]
    (yes (Build.branch v (body (.jmp ⟨s.nextJoin+1⟩ #[.var next])) (.jmp ⟨s.nextJoin⟩ #[])))
    (.jmp ⟨s.nextJoin+1⟩ #[.var lo]))

private theorem count_run (s : BuildState) (lo hi : VarId) (body : VarId → Build Arg) :
    (LLVMCde.countedRegisters lo hi body).run s = (do
      let i : VarId := ⟨s.nextVar⟩
      let (guard,u) ← (countTest i hi).run (captureAt s 1 2)
      let (next,t) ← (LLVMCde.countedStep i (body i)).run (captureAt u 0 0)
      pure (.erased,closeBlocks s t (countInstr s lo guard next u.instructions t.instructions))) := by
  let i : VarId := ⟨s.nextVar⟩
  let test (current : Option VarId) := countTest (current.getD lo) hi
  let step (current : Option VarId) : Build (Option VarId) := do
    let j := current.getD lo
    return some (← LLVMCde.countedStep j (body j))
  change ((Build.loop (some lo) test step).run s >>= _) = ((countTest i hi).run (captureAt s 1 2) >>= _)
  cases l : (countTest i hi).run (captureAt s 1 2) with
  | error msg =>
    simp [Build.loop,Build.freshJoin,Build.freshVar,Build.block,Build.append,StateT.run,StateT.bind,StateT.pure,Functor.map,StateT.map,
      MonadStateOf.modifyGet,StateT.modifyGet,modifyGet,modify,pure,bind,Except.bind,Except.pure,test,captureAt,i] at *
    rw [l]
  | ok pair =>
    obtain ⟨v,u⟩ := pair
    cases r : (LLVMCde.countedStep i (body i)).run (captureAt u 0 0) with
    | ok pair =>
      obtain ⟨next,t⟩ := pair
      have right : (step (some i)).run (captureAt u 0 0) = .ok (some next,t) := by
        change ((LLVMCde.countedStep i (body i)).run (captureAt u 0 0) >>= _) = _
        rw [r]; rfl
      rw [Build.loop_some (test := test) (body := step) (s := s) l right]
      change _ = ((LLVMCde.countedStep i (body i)).run (captureAt u 0 0) >>= _)
      rw [r]; rfl
    | error msg =>
      simp [Build.loop,Build.freshJoin,Build.freshVar,Build.block,Build.append,StateT.run,StateT.bind,StateT.pure,Functor.map,StateT.map,
        MonadStateOf.modifyGet,StateT.modifyGet,modifyGet,modify,pure,bind,Except.bind,Except.pure,test,step,captureAt,i] at *
      rw [l]
      simp only
      rw [r]

variable {env : Dim.Env} {σ : Region} {R : BodyRelation env}

private def IndexInput (R : BodyRelation env) (places : Nat → Nat) (st : σ.denoteIn env) (i : Nat) (idx : VarId) : Assertion :=
  fun M s r m => Environment R (depth σ) places st M s r m ∧ Holds (env := env) (depth σ) places .index i idx M s r m

/-- After an arbitrary returning body, the header operand is still live. The increment
on the back edge fits because the body is entered strictly below a representable bound. -/
private theorem increment {places : Nat → Nat} {st : σ.denoteIn env} {i : Nat} {idx : VarId}
    {source : Except Semantics.Fault (Unit × σ.denoteIn env)} {body : Build Arg}
    (sim : Simulation source body (IndexInput R places st i idx) (fun res _ => Environment R (depth σ) places res.2)) :
    Simulation source (LLVMCde.countedStep idx body)
      (fun M s r m => IndexInput R places st i idx M s r m ∧ i+1 < 2^M.width.bits)
      (fun res next M s r m => Environment R (depth σ) places res.2 M s r m ∧ WordAt next (fun _ => i+1) M s r m) := by
  let middle (z : Unit × σ.denoteIn env) : Assertion := fun M s r m =>
    (Environment R (depth σ) places z.2 M s r m ∧ WordAt idx (fun _ => i) M s r m) ∧ i+1 < 2^M.width.bits
  have kept := sim.consequence (P' := fun M s r m => IndexInput R places st i idx M s r m ∧ i+1 < 2^M.width.bits)
    (Q' := fun z _ => middle z) (fun _ _ _ _ h => h.1) (by
      intro M s u f g m m' z _ state scope pre result
      have before := (Holds.index_word pre.1.2).1
      have after := WordAt.stable idx (fun _ => i) M s u f g m state scope before
      exact ⟨⟨result,after⟩,pre.2⟩)
  let add := do Build.primitive (.binary .add .size) #[idx,←Build.literal .size 1]
  have shape' : Build.BodyAction add := .bind (.literal _ _) (fun _ => .primitive _ _)
  have tail (z : Unit × σ.denoteIn env) : Simulation (.ok z) add (middle z)
      (fun res next M s r m => Environment R (depth σ) places res.2 M s r m ∧ WordAt next (fun _ => i+1) M s r m) := by
    have stable : Stable (middle z) :=
      ((Environment.stable R _ _ _).and (WordAt.stable idx _)).and fun _ _ _ _ _ _ _ _ h => h
    have compute : Computes add (middle z) (fun _ => i+1) := by
      apply Computes.bind stable (Computes.literal .size 1 (middle z))
      intro one
      apply Computes.binary (.binary .add .size) (by intros _ _ eq; cases eq) idx one (fun _ => i) (fun _ => 1) _
        (fun _ _ _ _ h => h.1.1.2) (fun _ _ _ _ h => h.2)
      intro M s r m input
      change Except.ok (Eval.Value.word ((i+1)%2^M.width.bits),m) = _
      rw [Nat.mod_eq_of_lt input.1.2]
    have native := compute.toSimulation stable
    exact native.mapSource (fun _ => z) fun _ _ _ _ _ _ h => ⟨h.1.1.1,h.2⟩
  rw [← bind_pure source]
  exact Simulation.bind kept (fun _ => shape') (fun z _ => tail z)

private theorem counted {places : Nat → Nat} {st : σ.denoteIn env} (lo hi : Nat) (lower upper : VarId)
    (source : Nat → (Src env).Stm σ .unit) (body : VarId → Build Arg) (bodyState : ∀ i, Build.BodyAction (body i))
    (sim : ∀ i, i < hi → ∀ v state, Simulation (source i state) (body v) (IndexInput R places state i v)
      (fun res _ => Environment R (depth σ) places res.2)) :
    Simulation (Semantics.loop source lo (hi-lo) st) (LLVMCde.countedRegisters lower upper body)
      (fun M s regs m => (Environment R (depth σ) places st M s regs m ∧ WordAt lower (fun _ => lo) M s regs m) ∧
        WordAt upper (fun _ => hi) M s regs m ∧ hi < 2^M.width.bits)
      (fun res arg M s regs m => Environment R (depth σ) places res.2 M s regs m ∧ ResultRep (env := env) (depth σ) places .unit res.1 arg M s regs m) := by
  have stepState (i : VarId) : Build.BodyAction (LLVMCde.countedStep i (body i)) :=
    .bind (bodyState i) fun _ => .bind (.literal _ _) fun _ => .primitive _ _
  have full : Build.BodyAction (LLVMCde.countedRegisters lower upper body) :=
    .bind (.loop (some lower) (fun _ => .primitive _ _) (fun i => .bind (stepState (i.getD lower)) fun _ => .pure _)) (fun _ => .pure _)
  refine ⟨full,?_⟩
  intro s final result built base piece M ready f m k static res pre
  have state := full _ _ _ built
  rw [count_run] at built
  let idx : VarId := ⟨s.nextVar⟩
  cases lr : (countTest idx upper).run (captureAt s 1 2) with
  | error e => change ((countTest idx upper).run (captureAt s 1 2) >>= _) = _ at built; rw [lr] at built; cases built
  | ok pair =>
    obtain ⟨guard,u⟩ := pair
    change ((countTest idx upper).run (captureAt s 1 2) >>= _) = _ at built
    rw [lr] at built
    change ((LLVMCde.countedStep idx (body idx)).run (captureAt u 0 0) >>= _) = _ at built
    cases rr : (LLVMCde.countedStep idx (body idx)).run (captureAt u 0 0) with
    | error e => rw [rr] at built; cases built
    | ok pair =>
      obtain ⟨next,t⟩ := pair
      rw [rr] at built; cases built
      have testState : Build.BodyAction (countTest idx upper) := .primitive _ _
      obtain ⟨left⟩ := Span.exists_of_state (testState _ _ _ lr)
      obtain ⟨right⟩ := Span.exists_of_state (stepState _ _ _ _ rr)
      let instr := countInstr s lower guard next u.instructions t.instructions
      rw [piece.unique base (left.blocks right instr state)] at ready ⊢
      have inside := Installed.blocks left right ready (fun checked => by
        change WidthsChecked _ _ (.jdecl _ _ _ _) at checked
        cases checked with
        | jdecl header _ =>
          rw [left.captured_code] at header
          obtain ⟨wl,branch⟩ := (widths_prefix_iff ..).mp header
          obtain ⟨one,_⟩ := WidthsChecked.branch_blocks branch
          rw [right.captured_code] at one
          exact ⟨wl,((widths_prefix_iff ..).mp one).1⟩)
      have uv : s.nextVar+1 ≤ u.nextVar := left.state.vars
      have uj : s.nextJoin+2 ≤ u.nextJoin := left.state.joins
      have tj : u.nextJoin ≤ t.nextJoin := right.state.joins
      have tv : u.nextVar ≤ t.nextVar := right.state.vars
      have loV := Nat.le_trans (Nat.le_succ _) uv
      have loJ := Nat.le_trans (Nat.le_add_right ..) uj
      let data (src : σ.denoteIn env) : Assertion := fun M s r m => (Environment R (depth σ) places src M s r m ∧
        WordAt upper (fun _ => hi) M s r m) ∧ hi < 2^M.width.bits
      have dataStable (src : σ.denoteIn env) : Stable (data src) :=
        ((Environment.stable R _ _ _).and (WordAt.stable upper _)).and fun _ _ _ _ _ _ _ _ h => h
      let inv (src : σ.denoteIn env) regs mem := Resident M regs mem ∧ data src M s regs mem
      have free := Installed.header_free left right ready s.nextVar (Nat.le_refl _) (Nat.lt_succ_self _)
      have assign (src regs mem i room) (h : inv src regs mem) : inv src (regs.set s.nextVar (some (.word i)) room) mem := by
        let a := {f with regs}
        have saved := FrameScope.assign (v := s.nextVar) (j := s.nextJoin) a room (Nat.le_refl _) (.word i) k
        exact ⟨h.1.assign _ room free,dataStable src M s s a _ mem ⟨rfl,Nat.le_refl _⟩ saved h.2⟩
      have testRuns : Fragment M.width M.program M.stack M.layout (s.nextVar+1) (s.nextJoin+2) (codePrefix left.code)
          (fun pair : Nat × σ.denoteIn env => .ok (decide (pair.1<hi)))
          (fun pair regs m => inv pair.2 regs m ∧ Eval.lookup regs (.var idx) = .ok (.word pair.1))
          (fun pair bit regs m => inv pair.2 regs m ∧ Eval.lookup regs (.var guard) = .ok (.word (if bit then 1 else 0))) := by
        intro pair frame mem jump shape input
        obtain ⟨i,src⟩ := pair
        obtain ⟨⟨res,dat⟩,index⟩ := input
        let P : Assertion := fun _ _ r _ => Eval.lookup r (.var idx) = .ok (.word i) ∧ Eval.lookup r (.var upper) = .ok (.word hi)
        let G (_ : Machine) (_ : Eval.Memory) (raw : Eval.Value) := raw = .word (if decide (i<hi) then 1 else 0)
        have test := Reads.primitive (decide (i<hi)) (.cmp .ult .size) #[idx,upper] P G (by intros _ _ h; cases h)
          (fun _ _ _ _ _ ⟨idx,limit⟩ => ⟨_,_,lookup_two idx limit,rfl,rfl⟩)
        obtain ⟨cost,out,bound,steps,pc,scope,res,⟨_,raw,got,val⟩,same⟩ := (test mem).execute
          lr (base.capture 1 2) left M inside.1 frame mem jump shape res ⟨⟨index,WordAt.read (x := fun _ => hi) dat.1.2⟩,rfl⟩
        have saved := scope.restrict (Nat.le_succ _) (Nat.le_add_right s.nextJoin 2)
        exact ⟨cost,out,bound,steps,pc,scope,⟨res,same ▸ dataStable src M s s frame out.frame mem ⟨rfl,Nat.le_refl _⟩ saved dat⟩,
          val ▸ got⟩
      have bodyRuns : Fragment M.width M.program M.stack M.layout s.nextVar (s.nextJoin+2) (codePrefix right.code)
          (fun pair : Nat × σ.denoteIn env => source pair.1 pair.2)
          (fun pair regs m => inv pair.2 regs m ∧ Eval.lookup regs (.var idx) = .ok (.word pair.1) ∧ pair.1<hi)
          (fun pair result regs m => inv result.2 regs m ∧ Eval.lookup regs (.var next) = .ok (.word (pair.1+1))) := by
        intro pair frame mem jump shape input
        obtain ⟨i,src⟩ := pair
        obtain ⟨⟨res,dat⟩,index,lt⟩ := input
        have old := Environment.stable R (depth σ) places src M s (captureAt u 0 0) frame frame mem
          ⟨left.state.dims,loV⟩ (.refl frame) dat.1.1
        have fit : i+1 < 2^M.width.bits := Nat.lt_of_le_of_lt lt dat.2
        have valid : Holds (env := env) (depth σ) places .index i idx M (captureAt u 0 0) frame.regs mem :=
          ⟨uv,_,index,ValueRep.index.mpr ⟨rfl,Nat.lt_trans lt dat.2⟩⟩
        apply ((increment (sim i lt idx src)).execute rr ((left.based (base.capture 1 2)).capture 0 0)
          right M inside.2 frame mem jump shape res ⟨⟨old,valid⟩,fit⟩).post
        rintro result out ⟨pc,scope,res,ctx,word⟩
        have saved := scope.restrict loV loJ
        have limit := WordAt.stable upper (fun _ => hi) M s s frame out.frame mem ⟨rfl,Nat.le_refl _⟩ saved dat.1.2
        exact ⟨pc,scope.restrict loV uj,⟨res,⟨dat.1.1.transfer (.refl s) saved ctx.represented,limit⟩,dat.2⟩,word.read⟩
      have run := Fragment.countedWithIndex (lo := lo) assign (Nat.le_trans uj (Nat.le_trans tj ready.joins))
        (Nat.le_trans uv (Nat.le_trans tv ready.vars)) testRuns bodyRuns st f m k static
        ⟨⟨res,⟨pre.1.1,pre.2.1⟩,pre.2.2⟩,WordAt.read (x := fun _ => lo) pre.1.2⟩
      change RunsTo _ _ _ ⟨{f with body := Build.countedCode _ _ idx lower guard next u.instructions t.instructions k},m⟩ _ _
      rw [left.captured_code,right.captured_code]
      exact run.post fun _ out ⟨pc,scope,ok,⟨ctx,_⟩,_⟩ => ⟨pc,scope,ok,
        Environment.stable R _ _ _ _ _ _ out.frame out.frame _ ⟨state.dims,state.vars⟩ (.refl _) ctx,rfl⟩

private theorem countedState (lo hi : VarId) (target : VarId → Build Arg) (body : ∀ i, Build.BodyAction (target i)) :
    Build.BodyAction (LLVMCde.countedRegisters lo hi target) :=
  .bind (.loop (some lo) (fun _ => .primitive _ _) (fun i =>
    .bind (.bind (body (i.getD lo)) (fun _ => .bind (.literal _ _) (fun _ => .primitive _ _))) (fun _ => .pure _))) (fun _ => .pure _)

theorem Statement.for_ {a c : (Src env).Exp σ .index} {b d : Dst.Exp σ .index}
    {f : (Src env).Exp σ .index → (Src env).Stm σ .unit} {g : Dst.Exp σ .index → Dst.Stm σ .unit}
    (l : Expression R a b) (r : Expression R c d)
    (body : ∀ (x : (Src env).Exp σ .index) (v : VarId), Statement (R.bind x (LLVMCde.register v)) (f x) (g (LLVMCde.register v))) :
    Statement R ((Src env).for_ a c f) (Dst.for_ b d g) := by
  let code (i : VarId) := LLVMCde.statementAction (g (LLVMCde.register i))
  have ok (i : VarId) : Build.BodyAction (code i) := (body a i).state
  have shape (lo hi : VarId) := countedState lo hi code ok
  refine ⟨.bind l.state (fun lo => .bind r.state (shape lo)),fun places st => ?_⟩
  apply Reads.binary_then (Environment.stable R (depth σ) places st) (fun _ id => Operand.stable id _)
    (l.reads (depth σ) places st) (r.reads (depth σ) places st) shape
  intro lo lv hi hv
  have run := counted (R := R) (st := st) (places := places) lo hi lv hv (fun i => f (fun _ => .ok i)) code ok (by
    intro i _ v state
    apply ((body (fun _ => .ok i) v).runs places state).consequence (fun _ _ _ _ h => h.1.bind h.2)
    exact fun _ _ _ _ _ _ _ _ _ _ _ _ h => h.1.outer)
  exact run.consequence (fun _ _ _ _ h => ⟨⟨h.1.1,(Holds.index_word h.1.2).1⟩,Holds.index_word h.2⟩)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ h => h)

theorem Statement.forFin (d : Dim)
    {f : (Src env).Exp σ (.fin d) → (Src env).Stm σ .unit} {g : Dst.Exp σ (.fin d) → Dst.Stm σ .unit}
    (body : ∀ (x : (Src env).Exp σ (.fin d)) (v : VarId), Statement (R.bind x (LLVMCde.register v)) (f x) (g (LLVMCde.register v))) :
    Statement R ((Src env).forFin d f) (Dst.forFin d g) := by
  let code (i : VarId) := LLVMCde.statementAction (g (LLVMCde.register i))
  have ok (i : VarId) : Build.BodyAction (code i) := (body (fun _ => .error .outOfBounds) i).state
  have shape (lo hi : VarId) := countedState lo hi code ok
  have size := Expression.dim (R := R) (σ := σ) d
  refine ⟨.bind (.literal _ _) (fun lo => .bind size.state (shape lo)),fun places st => ?_⟩
  let E := Environment R (depth σ) places st
  let source (i : Nat) : (Src env).Stm σ .unit := fun state =>
    if h : i < d.eval env then f (fun _ => .ok ⟨i,h⟩) state else .error .outOfBounds
  let result := Semantics.loop source 0 (d.eval env) st
  have zero := (Computes.literal .size 0 E).toSimulation (Environment.stable R _ _ _)
  apply Simulation.bind (src := (.ok () : Except Semantics.Fault Unit)) (next := fun _ => result) zero
    (fun lo => .bind size.state (shape lo))
  intro _ lo
  let P : Assertion := fun M s r m => E M s r m ∧ WordAt lo (fun _ => 0) M s r m
  have stable : Stable P := (Environment.stable R _ _ _).and (WordAt.stable _ _)
  have length := (size.reads (depth σ) places st).post_ok (Q' := fun _ => Holds (env := env) (depth σ) places .index (d.eval env))
    (fun _ _ _ _ _ h => h)
  have bound := (length.consequence (P' := P) (fun _ _ _ _ h => h.1) (fun _ _ _ _ _ _ h => h)).toSimulation stable
  apply Simulation.bind (src := .ok (d.eval env)) (next := fun _ => result) bound (shape lo)
  intro _ hi
  have run := counted (R := R) (st := st) (places := places) 0 (d.eval env) lo hi source code ok (by
    intro i inside v state
    change Simulation (if h : i<d.eval env then _ else _) _ _ _
    rw [dite_eq_left inside]
    apply ((body (fun _ => .ok ⟨i,inside⟩) v).runs places state).consequence
    · intro M s regs m h
      obtain ⟨word,fit⟩ := Holds.index_word h.2
      exact h.1.bind (val := ⟨word.1,_,word.read,ValueRep.fin.mpr ⟨rfl,fit⟩⟩)
    · exact fun _ _ _ _ _ _ _ _ _ _ _ _ h => h.1.outer)
  exact run.consequence (fun _ _ _ _ h => ⟨h.1,Holds.index_word h.2⟩) (fun _ _ _ _ _ _ _ _ _ _ _ _ h => h)

end LeanGen.LLVM.Preservation
