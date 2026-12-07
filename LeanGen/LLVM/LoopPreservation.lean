import LeanGen.LLVM.BranchPreservation

/-! Repeated execution of the actual blocks emitted for Cde loops. -/

set_option autoImplicit false
namespace LeanGen.LLVM.Preservation
open Lean.IR (FnBody VarId Arg)
open Cde (Region Dim Ty)
private abbrev Src := Semantics.kernelOperations
private abbrev Dst := LLVMCde.kernelOperations

private def whileInstr (s : BuildState) (guard : VarId) (yes body : FnBody → FnBody) : BindingInstruction :=
  .joinPoint ⟨s.nextJoin⟩ #[] (.jdecl ⟨s.nextJoin+1⟩ #[]
    (yes (Build.branch guard (body (.jmp ⟨s.nextJoin+1⟩ #[])) (.jmp ⟨s.nextJoin⟩ #[])))
    (.jmp ⟨s.nextJoin+1⟩ #[]))

private def emitWhile (test : Build VarId) (body : Build Arg) : Build Arg := do
  Build.loop none (fun _ => test) (fun _ => do let _ ← body; pure none)
  return .erased

private theorem while_run {s : BuildState} (test : Build VarId) (body : Build Arg) :
    (emitWhile test body).run s = (do
      let (guard,u) ← test.run (captureAt s 0 2)
      let (_,t) ← body.run (captureAt u 0 0)
      pure (.erased,closeBlocks s t (whileInstr s guard u.instructions t.instructions))) := by
  cases l : test.run (captureAt s 0 2) with
  | error msg =>
    simp [emitWhile,Build.loop,Build.freshJoin,Build.freshVar,Build.block,Build.append,StateT.run,StateT.bind,StateT.pure,
      MonadStateOf.modifyGet,StateT.modifyGet,modifyGet,modify,pure,bind,Except.bind,Except.pure,captureAt] at *
    rw [l]
  | ok pair =>
    obtain ⟨v,u⟩ := pair
    cases r : body.run (captureAt u 0 0) with
    | ok pair =>
      obtain ⟨b,t⟩ := pair
      have loop := Build.loop_none l r
      change ((Build.loop none (fun _ => test) (fun _ => do let _ ← body; pure none)).run s >>= _) = (body.run (captureAt u 0 0) >>= _)
      rw [loop,r]
      rfl
    | error msg =>
      simp [emitWhile,Build.loop,Build.freshJoin,Build.freshVar,Build.block,Build.append,StateT.run,StateT.bind,StateT.pure,
        MonadStateOf.modifyGet,StateT.modifyGet,modifyGet,modify,pure,bind,Except.bind,Except.pure,captureAt] at *
      rw [l]
      simp only
      rw [r]

variable {env : Dim.Env} {R : BodyRelation env} {σ : Region}

theorem Statement.while_ {p : (Src env).Exp σ .bool} {q : Dst.Exp σ .bool}
    {a : (Src env).Stm σ .unit} {b : Dst.Stm σ .unit} (test : Expression R p q) (body : Statement R a b) :
    Statement R ((Src env).while_ p a) (Dst.while_ q b) := by
  let guard := LLVMCde.expressionAction q
  let step := LLVMCde.statementAction b
  have shape' : Build.BodyAction (emitWhile guard step) :=
    .bind (.loop none (fun _ => test.state) (fun _ => .bind body.state (fun _ => .pure _))) (fun _ => .pure _)
  refine ⟨shape', fun places initial => ⟨shape',?_⟩⟩
  intro s final value built base c M ready f m k static res pre
  change (emitWhile guard step).run s = _ at built
  have state := shape' _ _ _ built
  rw [while_run] at built
  cases lrun : guard.run (captureAt s 0 2) with
  | error e => rw [lrun] at built; cases built
  | ok pair =>
    obtain ⟨v,u⟩ := pair
    rw [lrun] at built
    change (step.run (captureAt u 0 0) >>= _) = _ at built
    cases rrun : step.run (captureAt u 0 0) with
    | error e => rw [rrun] at built; cases built
    | ok pair =>
      obtain ⟨_,t⟩ := pair
      rw [rrun] at built
      cases built
      obtain ⟨left⟩ := Span.exists_of_state (test.state _ _ _ lrun)
      obtain ⟨right⟩ := Span.exists_of_state (body.state _ _ _ rrun)
      let instr := whileInstr s v u.instructions t.instructions
      rw [c.unique base (left.blocks right instr state)] at ready ⊢
      have inside := Installed.blocks left right ready (fun checked => by
        change WidthsChecked _ _ (.jdecl _ _ _ _) at checked
        cases checked with
        | jdecl header _ =>
          rw [left.captured_code] at header
          obtain ⟨wl,branch⟩ := (widths_prefix_iff ..).mp header
          obtain ⟨one,_⟩ := WidthsChecked.branch_blocks branch
          rw [right.captured_code] at one
          exact ⟨wl,((widths_prefix_iff ..).mp one).1⟩)
      have uv : s.nextVar ≤ u.nextVar := left.state.vars
      have uj : s.nextJoin+2 ≤ u.nextJoin := left.state.joins
      have tj : u.nextJoin ≤ t.nextJoin := right.state.joins
      let inv (st : σ.denoteIn env) regs mem := Resident M regs mem ∧ Environment R (depth σ) places st M s regs mem
      have leftRun : Fragment M.width M.program M.stack M.layout s.nextVar (s.nextJoin+2)
          (codePrefix left.code) p inv (fun st bit regs mem => inv st regs mem ∧
            Eval.lookup regs (.var v) = .ok (.word (if bit then 1 else 0))) := by
        intro st frame mem k shape h
        obtain ⟨resident,hin⟩ := h
        have before := Environment.stable R (depth σ) places st M s (captureAt s 0 2) frame frame mem
          ⟨rfl,Nat.le_refl _⟩ (.refl frame) hin
        apply (((test.reads (depth σ) places st) mem).execute lrun (base.capture 0 2) left M inside.1
          frame mem k shape resident ⟨before,rfl⟩).post
        rintro bit out ⟨pc,scope,ok,val,same⟩
        have saved := scope.restrict (Nat.le_refl _) (Nat.le_add_right s.nextJoin 2)
        exact ⟨pc,scope,⟨ok,same ▸ hin.transfer (.refl s) saved hin.represented⟩,Holds.lookup_flag val⟩
      have rightRun : Fragment M.width M.program M.stack M.layout s.nextVar (s.nextJoin+2)
          (codePrefix right.code) a inv (fun _ result => inv result.2) := by
        intro st frame mem k shape h
        obtain ⟨resident,hin⟩ := h
        have before := Environment.stable R (depth σ) places st M s (captureAt u 0 0) frame frame mem
          ⟨left.state.dims,uv⟩ (.refl frame) hin
        apply ((body.runs places st).execute rrun ((left.based (base.capture 0 2)).capture 0 0) right M
          inside.2 frame mem k shape resident before).post
        rintro result out ⟨pc,scope,ok,hout,_⟩
        exact ⟨pc,scope.restrict uv uj,ok,hin.transfer (.refl s)
          (scope.restrict uv (Nat.le_trans (Nat.le_add_right ..) uj)) hout.represented⟩
      have run := Fragment.whileLoop (Nat.le_trans uj (Nat.le_trans tj ready.joins)) leftRun rightRun
        initial f m k static ⟨res,pre⟩
      change RunsTo _ _ _ ⟨{f with body := Build.whileCode _ _ u.instructions t.instructions v k},m⟩ _ _
      rw [left.captured_code,right.captured_code]
      exact run.post fun _ out ⟨pc,scope,ok,h⟩ => ⟨pc,scope,ok,
        Environment.stable R _ _ _ _ _ _ out.frame out.frame _ ⟨state.dims,state.vars⟩ (.refl _) h,rfl⟩

end LeanGen.LLVM.Preservation
