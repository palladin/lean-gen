import LeanGen.LLVM.ExpressionPreservation
import LeanGen.LLVM.CapturedBlocks

set_option autoImplicit false
namespace LeanGen.LLVM.Preservation
open Lean.IR (FnBody VarId)
open Cde (Region Dim Ty)

private def abortBlock (s : BuildState) : FnBody :=
  .vdecl ⟨s.nextVar⟩ .void (.fap (primName s.owner s.primitives.size) #[]) .unreachable

private def checkInstruction (s : BuildState) (v : VarId) : BindingInstruction :=
  .joinPoint ⟨s.nextJoin⟩ #[] (Build.branch v (.jmp ⟨s.nextJoin⟩ #[]) (abortBlock s))

private def checkState (s : BuildState) (v : VarId) : BuildState :=
  {s with
    nextJoin := s.nextJoin+1
    nextVar := s.nextVar+1
    primitives := s.primitives.push .abort
    instructions := s.instructions ∘ (checkInstruction s v).fill }

private theorem check_run (s : BuildState) (v : VarId) :
    (Build.check v).run s = .ok ((),checkState s v) := by rfl'

private def checkSpan (s : BuildState) (v : VarId) : Span s (checkState s v) :=
  ⟨[checkInstruction s v],[],Build.BodyAction.check v s () _ (check_run s v),rfl,rfl,by simp⟩

/-- A false guard takes the compiled abort edge. A true guard reaches the continuation
with the same heap, registers, and enclosing jump destinations. -/
theorem Reads.check (b : Bool) (v : VarId) (P : Assertion)
    (flag : ∀ M s regs m, P M s regs m → Eval.lookup regs (.var v) = .ok (.word (if b then 1 else 0))) :
    Reads (if b then .ok () else .error .outOfBounds) (Build.check v) P (fun _ _ _ _ _ _ => True) := by
  intro initial
  refine ⟨.check _, ?_⟩
  intro s t result built based c M inside f m k static resident input
  rw [check_run] at built
  cases built
  rw [c.unique based (checkSpan s v)] at inside ⊢
  let j : Lean.IR.JoinPointId := ⟨s.nextJoin⟩
  let jump := FnBody.jmp j #[]
  let branch := Build.branch v jump (abortBlock s)
  let entry : Configuration := ⟨{f with body := .jdecl j #[] k branch},m⟩
  have room : s.nextJoin < f.joins.size := by
    have same := congrArg FrameShape.joins static
    change f.joins.size = M.layout.joins at same
    rw [same]
    exact inside.joins
  let g : Eval.Frame := {f with body := branch, joins := f.joins.set s.nextJoin (some (#[],k)) room}
  have install : Steps M.width M.program M.stack entry ⟨g,m⟩ 1 :=
    fun _ => Eval.run_join (f := entry.frame) (j := j) rfl room
  have target : g.joins[j.idx]?.join = some (#[],k) := by simp [g,j]
  have scope : FrameScope s.nextVar s.nextJoin f g := FrameScope.install f room (Nat.le_refl _) #[] k branch
  have bit := flag M s f.regs m input.1
  cases b with
  | false =>
    let fail : Configuration := ⟨{g with body := abortBlock s},m⟩
    have choose : Steps M.width M.program M.stack ⟨g,m⟩ fail 1 :=
      fun fuel => Eval.run_case (f := g) (n := 0) rfl rfl bit
    have same := congrArg FrameShape.function static
    change f.function = M.layout.function at same
    have table : f.function.primitives[s.primitives.size]? = some .abort := same ▸ inside.table Array.getElem?_push_size
    have aborted : fail.run M.width M.program M.stack 1 = .error .aborted :=
      Eval.run_abort (f := fail.frame) (fuel := 0) (i := s.primitives.size) (x := ⟨s.nextVar⟩) (k := .unreachable)
        (by simp [fail,g,abortBlock,same,inside.owner]) table
    exact ⟨3, ((install.trans choose) 1).trans aborted⟩
  | true =>
    let pass : Configuration := ⟨{g with body := jump},m⟩
    have choose : Steps M.width M.program M.stack ⟨g,m⟩ pass 1 :=
      fun fuel => Eval.run_case (f := g) (n := 1) rfl rfl bit
    let out : Configuration := ⟨{g with body := k},m⟩
    have leave : Steps M.width M.program M.stack pass out 1 := fun _ => Eval.run_jump_empty rfl target
    exact ⟨3,out,Nat.zero_le _,(install.trans choose).trans leave,rfl,scope.movePC k,resident,trivial,input.2⟩

theorem Reads.guardThen {α β : Type} {src : Except Semantics.Fault α} {target : Build β}
    {P : Assertion} {Q : α → β → Assertion} (b : Bool) (v : VarId) (stable : Stable P)
    (flag : ∀ M s regs m, P M s regs m → Eval.lookup regs (.var v) = .ok (.word (if b then 1 else 0)))
    (shape : Build.BodyAction target) (ok : b = true → Reads src target P Q) :
    Reads (if b then src else .error .outOfBounds) (Build.check v >>= fun _ => target) P Q := by
  have guarded := Reads.check b v P flag
  cases b with
  | true =>
    exact Reads.bind (next := fun _ => src) stable guarded (fun _ => shape) fun _ _ =>
      (ok rfl).consequence (fun _ _ _ _ h => h.1) (fun _ _ _ _ _ _ h => h)
  | false =>
    intro initial
    refine ⟨.bind guarded.state (fun _ => shape),?_⟩
    intro s t val built base c M ready f m k static live input
    obtain ⟨_,u,ck,rest⟩ := Simulation.split_bind built
    rw [check_run] at ck
    cases ck
    have left := checkSpan s v
    obtain ⟨right⟩ := Span.exists_of_state (shape _ _ _ rest)
    rw [c.unique base (left.append right)] at ready ⊢
    change RunsTo _ _ _ ⟨{f with body := codePrefix (left.code ++ right.code) k},m⟩ _ _
    rw [codePrefix_append]
    exact (guarded initial).execute (check_run s v) base left M ready.split.1 f m _ static live input

private def choiceInstr (s : BuildState) (ty : NativeType) (test a b : VarId) (yes no : FnBody → FnBody) : BindingInstruction :=
  .joinPoint ⟨s.nextJoin⟩ #[⟨⟨s.nextVar⟩,false,ty.ir⟩]
    (Build.branch test (yes (.jmp ⟨s.nextJoin⟩ #[.var a])) (no (.jmp ⟨s.nextJoin⟩ #[.var b])))

private theorem choose_run {s : BuildState} (ty : NativeType) (test : VarId) (yes no : Build VarId) :
    (Build.choose ty test yes no).run s = (do
      let (a,u) ← yes.run (captureAt s 1 1)
      let (b,t) ← no.run (captureAt u 0 0)
      pure (⟨s.nextVar⟩,closeBlocks s t (choiceInstr s ty test a b u.instructions t.instructions))) := by
  cases l : yes.run (captureAt s 1 1) with
  | error msg =>
    simp [Build.choose,Build.freshJoin,Build.freshVar,Build.block,Build.append,StateT.run,StateT.bind,StateT.pure,
      MonadStateOf.modifyGet,StateT.modifyGet,modifyGet,modify,pure,bind,Except.bind,Except.pure,captureAt] at *
    rw [l]
  | ok pair =>
    obtain ⟨a,u⟩ := pair
    cases r : no.run (captureAt u 0 0) with
    | ok pair =>
      obtain ⟨b,t⟩ := pair
      rw [Build.choose_parts l r]
      change _ = (no.run (captureAt u 0 0) >>= _)
      rw [r]
      rfl
    | error msg =>
      simp [Build.choose,Build.freshJoin,Build.freshVar,Build.block,Build.append,StateT.run,StateT.bind,StateT.pure,
        MonadStateOf.modifyGet,StateT.modifyGet,modifyGet,modify,pure,bind,Except.bind,Except.pure,captureAt] at *
      rw [l]
      simp only
      rw [r]

/-- Only the selected operand executes, even if the other operand would fault. The
selected value is copied into the join's SSA parameter. -/
theorem Reads.choose {α : Type} {P : Assertion} (stable : Stable P)
    (Q : α → Machine → Eval.Memory → Eval.Value → Prop)
    (ty : NativeType) (bit : Bool) (test : VarId)
    (flag : ∀ M s regs m, P M s regs m → Eval.lookup regs (.var test) = .ok (.word (if bit then 1 else 0)))
    {yes no : Build VarId} {left right : Except Semantics.Fault α}
    (ls : Build.BodyAction yes) (rs : Build.BodyAction no)
    (l : bit = true → Reads left yes P (fun x v => Operand v (Q x)))
    (r : bit = false → Reads right no P (fun x v => Operand v (Q x))) :
    Reads (if bit then left else right) (Build.choose ty test yes no) P (fun x v => Operand v (Q x)) := by
  intro initial
  have shape' := Build.BodyAction.choose ty test ls rs
  refine ⟨shape',?_⟩
  intro s final result built base c M ready f m k static live input
  have shapeAll := shape' _ _ _ built
  rw [choose_run] at built
  cases lrun : yes.run (captureAt s 1 1) with
  | error e => rw [lrun] at built; cases built
  | ok pair =>
    obtain ⟨a,u⟩ := pair
    rw [lrun] at built
    change (no.run (captureAt u 0 0) >>= _) = _ at built
    cases rrun : no.run (captureAt u 0 0) with
    | error e => rw [rrun] at built; cases built
    | ok pair =>
      obtain ⟨b,t⟩ := pair
      rw [rrun] at built
      cases built
      obtain ⟨yesSpan⟩ := Span.exists_of_state (ls _ _ _ lrun)
      obtain ⟨noSpan⟩ := Span.exists_of_state (rs _ _ _ rrun)
      let instr := choiceInstr s ty test a b u.instructions t.instructions
      rw [c.unique base (yesSpan.blocks noSpan instr shapeAll)] at ready ⊢
      have inside := Installed.blocks yesSpan noSpan ready (fun checked => by
        obtain ⟨one,two⟩ := WidthsChecked.branch_blocks checked
        rw [yesSpan.captured_code] at one
        rw [noSpan.captured_code] at two
        exact ⟨((widths_prefix_iff ..).mp one).1,((widths_prefix_iff ..).mp two).1⟩)
      have uv : s.nextVar+1 ≤ u.nextVar := yesSpan.state.vars
      have tv : u.nextVar ≤ t.nextVar := noSpan.state.vars
      have uj : s.nextJoin+1 ≤ u.nextJoin := yesSpan.state.joins
      have tj : u.nextJoin ≤ t.nextJoin := noSpan.state.joins
      have free := Installed.header_free yesSpan noSpan ready s.nextVar (Nat.le_refl _) (Nat.lt_succ_self _)
      let pre (_ : Unit) regs mem := Resident M regs mem ∧ P M s regs mem ∧ mem = initial
      let out (_ : Unit) (x : α) (raw : Eval.Value) (mem : Eval.Memory) := Q x M mem raw ∧ mem = initial
      have arm {d e : BuildState} {code : Build VarId} {source : Except Semantics.Fault α} {v : VarId}
          (piece : Span d e) (entry : Based d) (ran : code.run d = .ok (v,e)) (allowed : Installed M piece)
          (vars : s.nextVar ≤ d.nextVar) (joins : s.nextJoin+1 ≤ d.nextJoin) (dims : d.dimensions = s.dimensions)
          {selected : Prop} (sim : selected → Reads source code P (fun x v => Operand v (Q x))) :
          Fragment M.width M.program M.stack M.layout s.nextVar (s.nextJoin+1) (codePrefix piece.code)
            (fun _ : Unit => source) (fun z regs mem => pre z regs mem ∧ selected)
            (fun z x regs mem => Resident M regs mem ∧ InRegister out v z x regs mem) := by
        intro z f m k static h
        obtain ⟨⟨res,old,same⟩,chosen⟩ := h
        have before := stable M s d f f m ⟨dims,vars⟩ (.refl f) old
        apply (((sim chosen) initial).execute ran entry piece M allowed f m k static res ⟨before,same⟩).post
        rintro x config ⟨pc,scope,res,⟨_,raw,got,val⟩,same⟩
        exact ⟨pc,scope.restrict vars joins,res,raw,got,val,same⟩
      have leftRun := arm yesSpan (base.capture 1 1) lrun inside.1 (Nat.le_succ _) (Nat.le_refl _) rfl l
      have rightRun := arm noSpan ((yesSpan.based (base.capture 1 1)).capture 0 0) rrun inside.2
        (Nat.le_trans (Nat.le_succ _) uv) uj yesSpan.state.dims r
      have bound : s.nextVar < t.nextVar := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans uv tv)
      have jump : s.nextJoin < t.nextJoin := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans uj tj)
      have run := Fragment.chooseKeeping (ty := ty) (fun _ : Unit => bit) pre (Resident M)
        (fun _ _ raw room h => h.assign raw room free)
        (Nat.lt_of_lt_of_le jump ready.joins) (Nat.lt_of_lt_of_le bound ready.vars)
        (fun _ _ _ h => flag _ _ _ _ h.2.1) leftRun rightRun () f m k static ⟨live,input⟩
      change RunsTo _ _ _ ⟨{f with body := Build.choiceCode _ _ test ty u.instructions t.instructions a b k},m⟩ _ _
      rw [yesSpan.captured_code,noSpan.captured_code]
      exact run.post fun _ out ⟨pc,scope,res,raw,read,valid,same⟩ => ⟨pc,scope,res,⟨bound,raw,read,valid⟩,same⟩

variable {env : Dim.Env} {σ : Region} {t : Ty} {R : BodyRelation env}

theorem Holds.lookup_flag {v : VarId} {bit : Bool} {n : Nat} {slots : Nat → Nat}
    {M : Machine} {s : BuildState} {regs : Eval.Registers} {m : Eval.Memory}
    (h : Holds (env := env) n slots .bool bit v M s regs m) : Eval.lookup regs (.var v) = .ok (.word (if bit then 1 else 0)) := by
  obtain ⟨_,raw,read,valid⟩ := h
  simpa only [ValueRep.flag.mp valid] using read

private theorem conditional {α : Type} {P : Assertion} (stable : Stable P)
    (Q : α → Machine → Eval.Memory → Eval.Value → Prop) (ty : NativeType)
    {n : Nat} {slots : Nat → Nat} {test : Except Semantics.Fault Bool} {guard yes no : Build VarId}
    {left right : Except Semantics.Fault α}
    (condition : Reads test guard P (Holds (env := env) n slots .bool))
    (l : Reads left yes P (fun x v => Operand v (Q x))) (r : Reads right no P (fun x v => Operand v (Q x))) :
    Reads (test >>= fun bit => if bit then left else right) (guard >>= fun v => Build.choose ty v yes no) P
      (fun x v => Operand v (Q x)) := by
  apply Reads.bind stable condition (fun v => .choose _ v l.state r.state)
  intro bit v
  exact Reads.choose (stable.and (Operand.stable v _)) Q ty bit v (fun _ _ _ _ h => Holds.lookup_flag h.2)
    l.state r.state (fun _ => l.consequence (fun _ _ _ _ h => h.1) (fun _ _ _ _ _ _ h => h))
    (fun _ => r.consequence (fun _ _ _ _ h => h.1) (fun _ _ _ _ _ _ h => h))

private theorem flagLiteral (bit : Bool) (n : Nat) (slots : Nat → Nat) (P : Assertion) :
    Reads (.ok bit) (Build.literal .flag (if bit then 1 else 0)) P (Holds (env := env) n slots .bool) := by
  apply (Reads.literal bit .flag (if bit then 1 else 0) P).post_ok
  rintro M s regs m v ⟨lo,raw,read,value,_⟩
  exact ⟨lo,raw,read,ValueRep.flag.mpr value⟩

private abbrev Src := Semantics.kernelOperations
private abbrev Dst := LLVMCde.kernelOperations

theorem Expression.cond [Cde.ByValue t]
    {p : (Src env).Exp σ .bool} {q : Dst.Exp σ .bool} {a x : (Src env).Exp σ t} {b y : Dst.Exp σ t}
    (guard : Expression R p q) (l : Expression R a b) (r : Expression R x y) :
    Expression R ((Src env).cond p a x) (Dst.cond q b y) :=
  ⟨.bind guard.state fun v => .choose _ v l.state r.state, fun n slots st =>
    conditional (Environment.stable R n slots st) _ _ (guard.reads n slots st) (l.reads n slots st) (r.reads n slots st)⟩

theorem Expression.and {a x : (Src env).Exp σ .bool} {b y : Dst.Exp σ .bool}
    (l : Expression R a b) (r : Expression R x y) : Expression R ((Src env).and a x) (Dst.and b y) :=
  ⟨.bind l.state fun v => .choose _ v r.state (.literal _ _), fun n slots st =>
    conditional (Environment.stable R n slots st) _ _ (l.reads n slots st) (r.reads n slots st) (flagLiteral false n slots _)⟩

theorem Expression.or {a x : (Src env).Exp σ .bool} {b y : Dst.Exp σ .bool}
    (l : Expression R a b) (r : Expression R x y) : Expression R ((Src env).or a x) (Dst.or b y) :=
  ⟨.bind l.state fun v => .choose _ v (.literal _ _) r.state, fun n slots st =>
    conditional (Environment.stable R n slots st) _ _ (l.reads n slots st) (flagLiteral true n slots _) (r.reads n slots st)⟩

theorem Expression.check [Cde.ByValue t]
    {a : (Semantics.kernelOperations env).Exp σ .bool} {b : LLVMCde.kernelOperations.Exp σ .bool}
    {x : (Semantics.kernelOperations env).Exp σ t} {y : LLVMCde.kernelOperations.Exp σ t}
    (guard : Expression R a b) (value : Expression R x y) :
    Expression R ((Semantics.kernelOperations env).check a x) (LLVMCde.kernelOperations.check b y) := by
  have tail (v : VarId) := Build.BodyAction.bind (Build.BodyAction.check v) (fun _ => value.state)
  refine ⟨.bind guard.state tail, fun n slots st => ?_⟩
  apply Reads.bind (Environment.stable R n slots st) (guard.reads n slots st) tail
  intro bit v
  refine Reads.guardThen bit v ((Environment.stable R n slots st).and (Operand.stable v _)) ?_ value.state ?_
  · exact fun _ _ _ _ h => Holds.lookup_flag h.2
  · intro _
    exact (value.reads n slots st).consequence (fun _ _ _ _ h => h.1) (fun _ _ _ _ _ _ h => h)

private def ifInstr (s : BuildState) (test : VarId) (yes no : FnBody → FnBody) : BindingInstruction :=
  .joinPoint ⟨s.nextJoin⟩ #[] (Build.branch test (yes (.jmp ⟨s.nextJoin⟩ #[])) (no (.jmp ⟨s.nextJoin⟩ #[])))

private def emitIf (v : VarId) (a b : Build Lean.IR.Arg) : Build Lean.IR.Arg := do
  Build.ifThenElse v (discard a) (discard b)
  return .erased

private theorem if_run (s : BuildState) (v : VarId) (a b : Build Lean.IR.Arg) :
    (emitIf v a b).run s = (do
      let (_,u) ← a.run (captureAt s 0 1)
      let (_,t) ← b.run (captureAt u 0 0)
      pure (.erased,closeBlocks s t (ifInstr s v u.instructions t.instructions))) := by
  simp [emitIf,Build.ifThenElse,Build.freshJoin,Build.block,Build.append,StateT.run,StateT.bind,StateT.pure,
    MonadStateOf.modifyGet,StateT.modifyGet,modifyGet,modify,pure,bind,Except.bind,Except.pure,discard,Functor.mapConst,StateT.map,captureAt]
  cases a {s with nextJoin := s.nextJoin+1, instructions := id} with
  | error msg => rfl
  | ok pair =>
    obtain ⟨x,u⟩ := pair
    simp only
    cases b {u with instructions := id} with
    | error msg => rfl
    | ok pair => obtain ⟨y,t⟩ := pair; rfl

theorem Statement.if_ {p : (Src env).Exp σ .bool} {q : Dst.Exp σ .bool}
    {a c : (Src env).Stm σ .unit} {b d : Dst.Stm σ .unit}
    (guard : Expression R p q) (l : Statement R a b) (r : Statement R c d) :
    Statement R ((Src env).if_ p a c) (Dst.if_ q b d) := by
  let yes := LLVMCde.statementAction b
  let no := LLVMCde.statementAction d
  have shape' (v : VarId) : Build.BodyAction (emitIf v yes no) :=
    .bind (.ifThenElse v (.bind l.state fun _ => .pure _) (.bind r.state fun _ => .pure _)) fun _ => .pure _
  refine ⟨.bind guard.state shape',fun slots st => ?_⟩
  apply Simulation.bind ((guard.reads (depth σ) slots st).toSimulation (Environment.stable R _ _ _)) shape'
  intro bit v
  refine ⟨shape' v,?_⟩
  intro s final result built base piece M ready f m k static res pre
  have state := shape' v _ _ _ built
  rw [if_run] at built
  cases lr : yes.run (captureAt s 0 1) with
  | error e => rw [lr] at built; cases built
  | ok pair =>
    obtain ⟨_,u⟩ := pair
    rw [lr] at built
    change (no.run (captureAt u 0 0) >>= _) = _ at built
    cases rr : no.run (captureAt u 0 0) with
    | error e => rw [rr] at built; cases built
    | ok pair =>
      obtain ⟨_,t⟩ := pair
      rw [rr] at built
      cases built
      obtain ⟨left⟩ := Span.exists_of_state (l.state _ _ _ lr)
      obtain ⟨right⟩ := Span.exists_of_state (r.state _ _ _ rr)
      let instr := ifInstr s v u.instructions t.instructions
      rw [piece.unique base (left.blocks right instr state)] at ready ⊢
      have inside := Installed.blocks left right ready (fun checked => by
        obtain ⟨wl,wr⟩ := WidthsChecked.branch_blocks checked
        rw [left.captured_code] at wl
        rw [right.captured_code] at wr
        exact ⟨((widths_prefix_iff ..).mp wl).1,((widths_prefix_iff ..).mp wr).1⟩)
      have uv : s.nextVar ≤ u.nextVar := left.state.vars
      have uj : s.nextJoin+1 ≤ u.nextJoin := left.state.joins
      have tj : u.nextJoin ≤ t.nextJoin := right.state.joins
      let join : Lean.IR.JoinPointId := ⟨s.nextJoin⟩
      let jump := FnBody.jmp join #[]
      let branch := Build.branch v (codePrefix left.code jump) (codePrefix right.code jump)
      have room : s.nextJoin < f.joins.size := by
        have same := congrArg FrameShape.joins static
        change f.joins.size = M.layout.joins at same
        rw [same]
        exact Nat.le_trans uj (Nat.le_trans tj ready.joins)
      let entry : Configuration := ⟨{f with body := .jdecl join #[] k branch},m⟩
      let g : Eval.Frame := {f with body := branch,joins := f.joins.set s.nextJoin (some (#[],k)) room}
      have install : Steps M.width M.program M.stack entry ⟨g,m⟩ 1 :=
        fun _ => Eval.run_join (f := entry.frame) (j := join) rfl room
      have active : g.joins[join.idx]?.join = some (#[],k) := by simp [g,join]
      have outer : FrameScope s.nextVar s.nextJoin f g := FrameScope.install f room (Nat.le_refl _) #[] k branch
      have hbit := Holds.lookup_flag pre.2
      let dst := closeBlocks s t instr
      let post (x : Unit × σ.denoteIn env) (out : Configuration) := out.frame.body = k ∧
        FrameScope s.nextVar s.nextJoin f out.frame ∧ Resident M out.frame.regs out.memory ∧
        Environment R (depth σ) slots x.2 M dst out.frame.regs out.memory ∧ Ty.unit = Ty.unit
      have arm {d e : BuildState} {cmd : (Src env).Stm σ .unit} {native : Dst.Stm σ .unit}
          {ret : Lean.IR.Arg} (part : Span d e) (entry' : Based d) (ran : (LLVMCde.statementAction native).run d = .ok (ret,e))
          (ok : Installed M part) (lo : s.nextVar ≤ d.nextVar) (joins : s.nextJoin+1 ≤ d.nextJoin)
          (dims : d.dimensions = s.dimensions) (sim : Statement R cmd native) :
          RunsTo M.width M.program M.stack ⟨{g with body := codePrefix part.code jump},m⟩ (cmd st) post := by
        have initial := Environment.stable R (depth σ) slots st M s d f g m ⟨dims,lo⟩ outer pre.1
        have run := (sim.runs slots st).execute ran entry' part M ok g m jump (outer.layout.trans static) res initial
        have both := run.bind (f := fun x => pure x) (post := post) (next := fun x out ⟨pc,scope,ok,ctx,_⟩ => by
          have active' : out.frame.joins[join.idx]?.join = some (#[],k) := by
            rw [scope.joinPoint join.idx joins]; exact active
          let after : Configuration := ⟨{out.frame with body := k},out.memory⟩
          have leave : Steps M.width M.program M.stack out after 1 := fun _ => Eval.run_jump_empty pc active'
          have saved := outer.trans (scope.restrict lo (Nat.le_trans (Nat.le_succ _) joins))
          exact ⟨1,after,Nat.zero_le _,leave,rfl,saved.movePC k,ok,pre.1.transfer state (saved.movePC k) ctx.represented,rfl⟩)
        cases h : cmd st <;> simpa [h] using both
      have choose (selected : Bool) (eq : bit = selected) :
          Steps M.width M.program M.stack ⟨g,m⟩ ⟨{g with body := if selected then codePrefix left.code jump else codePrefix right.code jump},m⟩ 1 := by
        rw [eq] at hbit
        intro fuel
        cases selected <;> exact Eval.run_case (f := g) rfl rfl hbit
      change RunsTo _ _ _ ⟨{f with body := .jdecl join #[] k (Build.branch v (u.instructions jump) (t.instructions jump))},m⟩ _ post
      rw [left.captured_code,right.captured_code]
      cases bit with
      | true => exact (install.trans (choose true rfl)).prepend (arm left (base.capture 0 1) lr inside.1 (Nat.le_refl _) (Nat.le_refl _) rfl l) (Nat.zero_le _)
      | false => exact (install.trans (choose false rfl)).prepend (arm right ((left.based (base.capture 0 1)).capture 0 0) rr inside.2 uv uj left.state.dims r) (Nat.zero_le _)

end LeanGen.LLVM.Preservation
