import LeanGen.LLVM.ExpressionPreservation

/-! Rules for evaluating call arguments, suspending the caller, and resuming it after a return. -/

set_option autoImplicit false
namespace LeanGen.LLVM.Preservation
open Lean.IR (Arg VarId FnBody)
open Cde (Dim Region Scalar)
open CdeTop (Param)

private def callState (s : BuildState) (fn : Function) (args : Array VarId) : BuildState :=
  {s with
    nextVar := s.nextVar+1
    callees := s.callees.insert fn.decl.name fn.signature
    instructions := s.instructions ∘ FnBody.vdecl ⟨s.nextVar⟩ fn.signature.result.ir (.fap fn.decl.name (args.map .var))}

private def callSpan (s : BuildState) (fn : Function) (args : Array VarId) : Span s (callState s fn args) :=
  ⟨[.bindVar ⟨s.nextVar⟩ fn.signature.result.ir (.fap fn.decl.name (args.map .var))], [],
    Build.BodyAction.call fn.decl.name fn.signature args s ⟨s.nextVar⟩ _ (by rfl'), rfl, rfl, by simp⟩

/-- A completed call uses the callee contract at the actual heap and pending call stack.
The caller sees its original heap on return, including its locally allocated arrays. -/
private theorem reads_call {r : Scalar} (src : Except Semantics.Fault r.denote) (fn : Function)
    (args : Array VarId) (P : Assertion)
    (effect : ∀ M s regs m, P M s regs m → ∃ values,
      (args.map .var).mapM (Eval.lookup regs) = .ok values ∧
      primIndex? M.layout.function.decl.name fn.decl.name = none ∧
      M.program.find? (·.decl.name == fn.decl.name) = some fn ∧
      ProcedureExecution M.width M.program fn values m r src) :
    Reads src (Build.call fn.decl.name fn.signature args) P
      (fun x v => Operand v fun _ _ raw => raw.decodeScalar r = some x) := by
  intro initial
  refine ⟨.call _ _ _, ?_⟩
  intro s t v built base c M ready f m k static live input
  have generated : (Build.call fn.decl.name fn.signature args).run s = .ok (⟨s.nextVar⟩,callState s fn args) := by rfl'
  rw [generated] at built
  cases built
  cases c.unique base (callSpan s fn args)
  have room : s.nextVar < f.regs.size := by
    have same : f.regs.size = M.layout.registers := congrArg FrameShape.registers static
    rw [same]
    exact ready.vars
  have free (slot : StackSlot) (hs : slot ∈ M.slots) : s.nextVar ≠ slot.var.idx := by
    rintro eq
    exact List.not_mem_nil (ready.reserved slot hs (Nat.le_of_eq eq) (eq ▸ Nat.lt_succ_self _))
  obtain ⟨values,read,named,found,exec⟩ := effect M s f.regs m input.1
  obtain ⟨callee,entered,allStacks⟩ := exec.body
  let start : Eval.Frame := {f with body := codePrefix (callSpan s fn args).code k}
  let caller : Eval.Frame := {f with body := k}
  let stack : Eval.Stack := (⟨s.nextVar⟩,caller) :: M.stack
  have sameFn : f.function = M.layout.function := congrArg FrameShape.function static
  have into (fuel : Nat) : Eval.run M.width M.program (fuel+1) start M.stack m =
      Eval.run M.width M.program fuel callee stack m :=
    Eval.run_call (f := start) (dst := ⟨s.nextVar⟩) (k := k) rfl (show primIndex? f.function.decl.name fn.decl.name = none from sameFn ▸ named)
      read found entered fuel
  have ran := allStacks stack
  cases src with
  | ok x =>
    obtain ⟨cost,out,_,steps,arg,raw,pc,lookup,decode,heap⟩ := ran
    let after : Configuration := ⟨{caller with regs := f.regs.set s.nextVar (some raw) room},m⟩
    refine ⟨1+cost+1,after,Nat.zero_le _,?_,rfl,FrameScope.assign f room (Nat.le_refl _) raw k,
      live.assign raw room free,⟨Nat.lt_succ_self _,raw,by simp [after, Eval.lookup],decode⟩,input.2⟩
    intro fuel
    change Eval.run _ _ _ start _ _ = _
    rw [show fuel + (1+cost+1) = ((fuel+1)+cost)+1 by omega, into]
    apply (steps (fuel+1)).trans
    exact (Eval.run_return_to (dst := ⟨s.nextVar⟩) (caller := caller) pc lookup room fuel).trans (by rw [heap])
  | error fault => cases fault with
    | outOfBounds => obtain ⟨cost,h⟩ := ran; exact ⟨cost+1,(into cost).trans h⟩
    | diverged => intro fuel; cases fuel with | zero => rfl | succ fuel => exact (into fuel).trans (ran fuel)
    | timeout | invalidProcedure => exact ran

private inductive ArgumentRegisters (regs : Eval.Registers) (limit : Nat) : Array VarId → Array Eval.Value → Prop where
  | nil : ArgumentRegisters regs limit #[] #[]
  | push {ids values id v} : ArgumentRegisters regs limit ids values → id.idx < limit →
      Eval.lookup regs (.var id) = .ok v → ArgumentRegisters regs limit (ids.push id) (values.push v)

private theorem ArgumentRegisters.read {regs : Eval.Registers} {limit : Nat} {ids values}
    (h : ArgumentRegisters regs limit ids values) :
    (ids.map .var).mapM (Eval.lookup regs) = .ok values := by
  induction h with
  | nil => rfl'
  | @push ids values id v _ _ read ih =>
    rw [← Array.append_singleton, Array.map_append, Array.mapM_append, ih, lookup_one read]
    rfl

private theorem ArgumentRegisters.frame {ids values} {f g : Eval.Frame} {s t joins : Nat}
    (h : ArgumentRegisters f.regs s ids values) (room : s ≤ t) (keep : FrameScope s joins f g) :
    ArgumentRegisters g.regs t ids values := by
  induction h with
  | nil => exact .nil
  | @push _ _ id _ _ bound read ih =>
    exact .push ih (Nat.lt_of_lt_of_le bound room) (by simpa only [Eval.lookup, keep.register id.idx bound] using read)

private def Pending (fn : Function) {r : Scalar} (ps : List Param) (f : Semantics.Proc r ps) (ids : Array VarId) : Assertion :=
  fun M s regs m => ∃ values, ArgumentRegisters regs s.nextVar ids values ∧
    (∀ owner, primIndex? owner fn.decl.name = none) ∧ M.program.find? (·.decl.name == fn.decl.name) = some fn ∧
    ∀ rest : Actuals M.width m ps, ProcedureExecution M.width M.program fn (rest.raw values) m r (rest.apply f)

private theorem pending_stable (fn : Function) {r : Scalar} (ps : List Param) (f : Semantics.Proc r ps) (ids : Array VarId) :
    Stable (Pending fn ps f ids) := by
  rintro M s t before after m room keep ⟨values,regs,named,found,tail⟩
  exact ⟨values,regs.frame room.vars keep,named,found,tail⟩

/-- A partial application accepts any preserved remaining arguments. Once saturated,
it is an ordinary scalar expression and can occur inside any expression or statement. -/
def CallPreserved {env : Dim.Env} (R : BodyRelation env) (σ : Region) (r : Scalar) :
    (ps : List Param) → CdeTop.Call ((Semantics.kernelOperations env).Exp σ) r ps →
      CdeTop.Call (LLVMCde.kernelOperations.Exp σ) r ps → Prop
  | [], a, b => Expression R a b
  | .base _ :: ps, a, b => ∀ {x y}, Expression R x y → CallPreserved R σ r ps (a x) (b y)
  | .array _ :: ps, a, b => ∀ {n x y}, Expression R x y → CallPreserved R σ r ps (@a n x) (@b n y)

private structure CallPrefix {env : Dim.Env} (R : BodyRelation env) (σ : Region) (r : Scalar)
    (fn : Function) (ps : List Param) (src : σ.denoteIn env → Except Semantics.Fault (Semantics.Proc r ps))
    (args : Build (Array VarId)) : Prop where
  state : Build.BodyAction args
  reads (n : Nat) (slots : Nat → Nat) (st : σ.denoteIn env) :
    Reads (src st) args (Environment R n slots st) (Pending fn ps)

private theorem apply_preserved {env : Dim.Env} {R : BodyRelation env} {σ : Region} {r : Scalar}
    (fn : Function) (ps : List Param) (src : σ.denoteIn env → Except Semantics.Fault (Semantics.Proc r ps))
    (args : Build (Array VarId)) (acc : CallPrefix R σ r fn ps src args) :
    CallPreserved R σ r ps (Semantics.applyProc ps src) (LLVMCde.applyCall fn ps args) := by
  induction ps generalizing args with
  | nil =>
    refine ⟨.bind acc.state (fun ids => .call _ _ ids), fun n slots st => ?_⟩
    apply Reads.bind (Environment.stable R n slots st) (acc.reads n slots st) (fun ids => .call _ _ ids)
    intro result ids
    apply (reads_call result fn ids _ ?_).consequence (fun _ _ _ _ h => h)
    · rintro M s regs m x v ⟨bound,raw,read,decoded⟩
      exact ⟨bound,raw,read,ValueRep.scalar.mpr decoded⟩
    · rintro M s regs m ⟨_,values,registers,named,found,tail⟩
      exact ⟨values,registers.read,named _,found,tail .nil⟩
  | cons p ps ih =>
    cases p with
    | base k =>
      intro x y he
      apply ih
      refine ⟨.bind acc.state (fun ids => .bind he.state fun v => .pure (ids.push v)), fun n slots st => ?_⟩
      apply Reads.binary (Environment.stable R n slots st) (pending_stable fn _)
        (acc.reads n slots st) (he.reads n slots st) (fun ids v => .pure (ids.push v))
      intro f ids x v
      apply Reads.pure
      rintro M s regs m ⟨⟨_,values,prior,named,found,tail⟩,bound,raw,read,rep⟩
      exact ⟨values.push raw,prior.push bound read,named,found,fun rest => tail (.base x raw (ValueRep.scalar.mp rep) rest)⟩
    | array k =>
      intro d x y he
      have size := Expression.dim (R := R) (σ := σ) d
      apply ih
      refine ⟨.bind acc.state (fun ids => .bind size.state fun len => .bind he.state fun v => .pure ((ids.push len).push v)), ?_⟩
      intro n slots st
      let P := Environment R n slots st
      have keep := Environment.stable R n slots st
      apply Reads.bind keep (acc.reads n slots st)
        (fun ids => .bind size.state fun len => .bind he.state fun v => .pure ((ids.push len).push v))
      intro f ids
      let Pre : Assertion := fun M s regs m => P M s regs m ∧ Pending fn (.array k :: ps) f ids M s regs m
      have lenReads : Reads (.ok (d.eval env)) (LLVMCde.dimension d) Pre
          (fun _ v => Holds (env := env) n slots .index (d.eval env) v) :=
        ((size.reads n slots st).post_ok (Q' := fun _ v => Holds (env := env) n slots .index (d.eval env) v)
          (fun _ _ _ _ _ h => h)).consequence
          (fun _ _ _ _ h => h.1) (fun _ _ _ _ _ _ h => h)
      have valReads := (he.reads n slots st).consequence (P' := Pre) (fun _ _ _ _ h => h.1)
        (fun _ _ _ _ _ _ h => h)
      apply Reads.binary (op := fun (_ : Nat) (xs : Vector k.denote (d.eval env)) => .ok (f xs.toArray))
        (keep.and (pending_stable fn _ f ids)) (fun _ v => Operand.stable v _)
        lenReads valReads (fun len v => .pure ((ids.push len).push v))
      intro _ len xs v
      apply Reads.pure
      rintro M s regs m ⟨⟨⟨_,values,prior,named,found,tail⟩,lo,word,readSize,lim⟩,bound,raw,read,rep⟩
      obtain ⟨rfl,_⟩ := ValueRep.index.mp lim
      have view := bufferView_iff_captured.mpr (rep slots fun _ _ => rfl)
      have observed : Eval.lookup regs (.var len) = .ok (.word xs.toArray.size) := by simpa using readSize
      exact ⟨_,(prior.push lo observed).push bound read,named,found,fun rest => tail (.array xs.toArray raw view rest)⟩

/-- Calling any previously related definition preserves all scalar and buffer applications. -/
theorem call_preserved {env : Dim.Env} {R : BodyRelation env} {σ : Region} {r : Scalar} {ps : List Param}
    {a b} (related : R.symbol ps r a b) :
    CallPreserved R σ r ps ((Semantics.kernelOperations env).call a) (LLVMCde.kernelOperations.call b) := by
  apply apply_preserved
  refine ⟨.pure #[], fun _ _ _ => Reads.pure _ _ ?_⟩
  intro M s regs m ctx
  have callee := ctx.symbols related
  exact ⟨#[],.nil,callee.named,callee.found,callee.invoke m⟩

end LeanGen.LLVM.Preservation
