import LeanGen.VerifiedCCde.Preservation.Operands
import LeanGen.VerifiedCCde.Preservation.External

/-! Generated calls occur at the root of a full expression. A step either
advances an operand or invokes the function with all operands evaluated. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

variable {w : World} {f : Store} {fn : Expr} {args : Array Expr} {ty : FunType}
    {rs : List RExpr} {vs : List Val} {r t e : RExpr} {l : Option Event} {s : State}
    {ec : ExprCont} {k : Cont} {stk : List Frame}

abbrev invoking (fn : Expr) (args : Array Expr) (ty : FunType) (rs : List RExpr) :=
  RExpr.op (.call fn args ty false) ty.ret rs

abbrev Arguments (w : World) (f : Store) := Operands ⟨w.program, f.act⟩ f.mem

theorem Arguments.focus (h : Arguments w f rs vs) (plug : Plug (invoking fn args ty rs) r t e) :
    r = invoking fn args ty rs ∨ Inert w.program f.act f.mem r := by
  cases plug with
  | here => exact .inl rfl
  | kid mem sub => exact .inr ((h.quiet (List.mem_of_getElem? mem)).safe _ _ _ sub)

theorem Arguments.callRoot (h : Arguments w f rs vs) {fn' args' ty' gen rt kids}
    (plug : Plug (invoking fn args ty rs) (.op (.call fn' args' ty' gen) rt kids) t e) :
    kids = rs ∧ e = t := by
  cases plug with
  | here => exact ⟨rfl, rfl⟩
  | kid mem sub =>
    have inert := (h.quiet (List.mem_of_getElem? mem)).safe _ _ _ sub
    exact (inert.notCall _ _ _ _ _ _ rfl).elim

theorem Arguments.noConflict (h : Arguments w f rs vs) :
    ¬ ExprConflict (invoking fn args ty rs) := by
  apply reads_noConflict
  exact h.reads

private theorem call_noUB :
    ¬ RedUB ⟨w.program, f.act⟩ (invoking fn args ty rs) f.mem := by
  unfold invoking
  intro ub
  cases ub with
  | placed _ slice => simp [RedInSlice, NodeInSlice] at slice
  | picked _ hr => simp [RedReadsChar, readTarget] at hr
  | nullptrAccess hn => simp [NullptrRedex] at hn
  | earlyRead | earlyVolObj | held => simp_all [compoundLhs]
  | bitField _ hb _ => cases hb
  | volObj ha | volAgg ha => simp [accessed] at ha
  | volBitField ha => simp [bfAccessed] at ha
  | volVa ha => simp [vaAccessed] at ha

theorem Arguments.builtin (h : Arguments w f rs vs)
    (plug : Plug (invoking fn args ty rs) r t e) : r.isBuiltin = false := by
  rcases h.focus plug with rfl | inert
  · rfl
  · exact inert.notBuiltin

theorem Arguments.reduce {m' : Mem} (h : Arguments w f rs vs)
    (mv : Move ⟨w.program, f.act⟩ f.mem (invoking fn args ty rs) e m') :
    ∃ ts, e = invoking fn args ty ts ∧ OperandMove ⟨w.program, f.act⟩ f.mem rs ts m' := by
  obtain ⟨_, _, plug, red⟩ := mv
  cases plug with
  | here =>
    unfold invoking at red
    cases red <;> simp_all [storeLhs, compoundLhs, liftThrough, vmStride]
  | kid mem sub => exact ⟨_, rfl, .ofFocus mem ⟨_, _, sub, red⟩⟩

def AllowsCall (w : World) (f : Store) (rs : List RExpr) : Prop :=
  ∀ p vs fps b (blk : VerifiedCC.C.Block) sym (mem : Mem),
    valsOf rs = some (.ptr p :: vs, fps) → f.mem.norm p = .blk b 0 →
    f.mem.blocks b = some blk → blk.kind = .function none sym →
    (w.environment.contract sym).pre (w.program.profile f.act.unit).std f.log
      (vs.map mem.argView) mem.sharedView

abbrev Starts (w : World) (f : Store) (fn : Expr) (args : Array Expr) (ty : FunType)
    (rs : List RExpr) (ec : ExprCont) (k : Cont) (stk : List Frame) :=
  CallStep w.program w.environment f.log (invoking fn args ty rs) ec k f.act stk f.mem

theorem Arguments.ready (h : Arguments w f rs vs) (call : Starts w f fn args ty rs ec k stk l s) :
    Ready rs := by
  cases call
  all_goals
    obtain ⟨eq, _⟩ := h.callRoot ‹Plug _ (.op (.call _ _ _ _) _ _) _ _›
    rw [← eq]
    exact ready_of_vals ‹_›

theorem Arguments.step (h : Arguments w f rs vs) (hc : NotAsm ec)
    (permitted : Ready rs → AllowsCall w f rs)
    (progress : Ready rs → ∃ l s, Starts w f fn args ty rs ec k stk l s)
    (st : Step w.program w.environment f.log (.expr (invoking fn args ty rs) ec k f.act stk f.mem) l s) :
    (Ready rs ∧ Starts w f fn args ty rs ec k stk l s) ∨
    (l = none ∧ ∃ ts, s = .expr (invoking fn args ty ts) ec k f.act stk f.mem ∧
      Earlier ⟨w.program, f.act⟩ f.mem ts rs) := by
  have atNode := fun {r x y} (p : Plug (invoking fn args ty rs) r x y) => h.focus p
  have atReturn := fun {r x y} (p : PlugRet (invoking fn args ty rs) r x y) =>
    h.focus (plug_of_return p).choose_spec
  cases st
  all_goals try exact absurd rfl (hc _ _ _ _ _)
  case call =>
    have call := ‹CallStep _ _ _ _ _ _ _ _ _ _ _›
    exact .inl ⟨h.ready call, call⟩
  case exprStep =>
    rename_i r x y m' _ pos red
    have plug : Plug (invoking fn args ty rs) r x y := by
      unfold PlugRed at pos
      split at pos
      · rename_i hb
        have := h.builtin (plug_of_return pos).choose_spec
        simp [hb] at this
      · exact pos
    obtain ⟨ts, rfl, mv⟩ := h.reduce ⟨r, x, plug, red⟩
    obtain ⟨eq, _⟩ := h.next mv
    subst m'
    exact .inr ⟨rfl, ts, rfl, mv⟩
  all_goals exfalso
  case callUB =>
    obtain ⟨eq, _⟩ := h.callRoot ‹Plug _ (.op (.call _ _ _ _) _ _) _ _›
    exact ‹¬ ∃ l s, CallStep _ _ _ _ _ _ _ _ _ l s› (progress (by rw [← eq]; assumption))
  case callPreUB =>
    obtain ⟨eq, _⟩ := h.callRoot ‹Plug _ (.op (.call _ _ _ _) _ _) _ _›
    subst_vars
    have good := permitted (ready_of_vals ‹_›)
    exact ‹¬ (w.environment.contract _).pre _ _ _ _›
      (good _ _ _ _ _ _ _ ‹_› ‹_› ‹_› ‹_›)
  case exprConflictUB => exact h.noConflict ‹_›
  case exprUB =>
    rcases atNode ‹Plug _ _ _ _› with rfl | inert
    · simp [invoking, RedInSlice, NodeInSlice] at *
    · exact ‹¬ ∃ _ _, _› (inert.slice ‹_›)
  case exprUBSome =>
    rcases atNode ‹Plug _ _ _ _› with rfl | inert
    · exact call_noUB ‹_›
    · exact inert.notUB ‹_›
  case alloca => exact absurd (h.builtin (plug_of_return ‹PlugRet _ _ _ _›).choose_spec) (by simp [RExpr.isBuiltin])
  case allocaUB => exact absurd (h.builtin ‹Plug _ _ _ _›) (by simp [RExpr.isBuiltin])
  case trap => exact absurd (h.builtin ‹Plug _ _ _ _›) (by simp [RExpr.isBuiltin])
  case vol =>
    rcases atNode ‹Plug _ _ _ _› with rfl | inert
    · cases ‹VolStep _ _ _ _ _ _›
    · exact inert.notVol _ _ _ _ ‹_›
  case volUB =>
    rcases atNode ‹Plug _ _ _ _› with rfl | inert
    · simp [invoking, VolRedex] at *
    · exact inert.notVolRedex ‹_›
  case atomic =>
    rcases atReturn ‹PlugRet _ _ _ _› with rfl | inert
    · cases ‹AtomicStep _ _ _ _ _ _›
    · exact inert.notAtomic _ _ _ _ _ ‹_›
  case atomicVol =>
    rcases atReturn ‹PlugRet _ _ _ _› with rfl | inert
    · cases ‹AtomicVolStep _ _ _ _ _ _ _›
    · exact inert.notAtomicVol _ _ _ _ _ ‹_›
  case atomicUB =>
    rcases atNode ‹Plug _ _ _ _› with rfl | inert
    · simp [invoking, AtomicRedex, AtomicNodeIn] at *
    · exact inert.notAtomicRedex ‹_›
  case atomicVolUB =>
    rcases atNode ‹Plug _ _ _ _› with rfl | inert
    · simp [invoking, AtomicRedex, AtomicNodeIn] at *
    · exact inert.notAtomicRedex ‹_›
  case atomicUBSome =>
    rcases atNode ‹Plug _ _ _ _› with rfl | inert
    · cases ‹AtomicUBSome _ _ _›
    · exact inert.notAtomicUBSome _ _ ‹_›
  case exprAggUB =>
    rcases atNode ‹Plug _ _ _ _› with eq | inert
    · cases eq; simp [AggNodeIn] at *
    · exact inert.notAgg _ _ _ rfl ‹_›
  case stmtExprS =>
    rcases atNode ‹Plug _ _ _ _› with eq | inert
    · cases eq
    · exact inert.notStmtExpr _ _ _ _ _ _ rfl
  case stmtExprUB =>
    rcases atNode ‹Plug _ _ _ _› with eq | inert
    · cases eq
    · exact inert.notStmtExpr _ _ _ _ _ _ rfl
  case volRMW =>
    rcases atNode ‹Plug2 _ _ _ _ _ _›.plug with rfl | inert
    · cases ‹VolRMW _ _ _ _ _ _ _›
    · exact inert.notVolRMW _ _ _ _ _ _ ‹_›
  case volRMWReadConflictUB =>
    rcases atNode ‹Plug2 _ _ _ _ _ _›.plug with rfl | inert
    · cases ‹VolRMW _ _ _ _ _ _ _›
    · exact inert.notVolRMW _ _ _ _ _ _ ‹_›
  case volRMWUB =>
    rcases atNode ‹Plug _ _ _ _› with rfl | inert
    · simp [invoking, VolRMWRedex] at *
    · exact inert.notVolRMWRedex ‹_›

variable {Q : State → Prop}

theorem Arguments.advance (h : Arguments w f rs vs) (hc : NotAsm ec)
    (finish : ∀ ts, Arguments w f ts vs → Ready ts →
      Exec w.program w.environment f.log Q (.expr (invoking fn args ty ts) ec k f.act stk f.mem)) :
    Exec w.program w.environment f.log Q (.expr (invoking fn args ty rs) ec k f.act stk f.mem) := by
  induction h.terminates with
  | intro rs _ ih =>
    by_cases done : Ready rs
    · exact finish rs h done
    have next {l s}
        (st : Step w.program w.environment f.log (.expr (invoking fn args ty rs) ec k f.act stk f.mem) l s) :
        l = none ∧ ∃ ts, s = .expr (invoking fn args ty ts) ec k f.act stk f.mem ∧
          Earlier ⟨w.program, f.act⟩ f.mem ts rs :=
      (h.step hc (fun d => (done d).elim) (fun d => (done d).elim) st).resolve_left (fun call => done call.1)
    refine .step ?_ (fun _ _ st => (next st).1) ?_
    · obtain ⟨_, mv⟩ := h.progress done
      obtain ⟨i, _, _, atIndex, ⟨_, _, plug, red⟩, rfl⟩ := mv.focus
      exact step_of_red h.noConflict ((h.quiet (List.mem_of_getElem? atIndex)).safe _ _ _ plug).notBuiltin
        (.kid atIndex plug) red
    · intro _ st
      obtain ⟨_, _, rfl, mv⟩ := next st
      exact ih _ mv (h.next mv).2

theorem Arguments.complete (h : Arguments w f rs vs) (hc : NotAsm ec) (done : Ready rs)
    (permitted : AllowsCall w f rs) (progress : ∃ l s, Starts w f fn args ty rs ec k stk l s)
    (st : Step w.program w.environment f.log (.expr (invoking fn args ty rs) ec k f.act stk f.mem) l s) :
    Starts w f fn args ty rs ec k stk l s := by
  rcases h.step hc (fun _ => permitted) (fun _ => progress) st with ⟨_, call⟩ | ⟨_, _, _, move⟩
  · exact call
  · obtain ⟨_, _, _, atIndex, mv, _⟩ := move.focus
    exact (mv.impossible (done _ (List.mem_of_getElem? atIndex))).elim

theorem Arguments.invoke {b : Nat} {post : Config → Prop}
    (h : Arguments w f rs (.ptr (.blk b 0) :: vs)) (hc : NotAsm ec) (done : Ready rs)
    (permitted : AllowsCall w f rs)
    (progress : ∃ l s, Starts w f fn args ty rs ec k stk l s)
    (continuation : ∀ l s, Starts w f fn args ty rs ec k stk l s →
      Internal l ∧ Reaches w post (s, f.log ++ l.toList)) :
    Reaches w post (.expr (invoking fn args ty rs) ec k f.act stk f.mem, f.log) := by
  refine .step ?_ ?_ ?_
  · obtain ⟨_, values, _, closed⟩ := h.result done
    have rmw : (invoking fn args ty rs).rmwOpen = false := by
      cases rs with
      | nil => simp [valsOf] at values
      | cons x xs =>
        cases x <;> simp [valsOf] at values
        simp [RExpr.rmwOpen, heldRead, closed]
    obtain ⟨l, s, step⟩ := progress
    exact ⟨l, (s, f.log ++ l.toList), ⟨.call h.noConflict step rmw, rfl⟩, trivial⟩
  · intro l d step
    exact (continuation _ _ (h.complete hc done permitted progress step.1.1)).1
  · rintro l ⟨s, log⟩ ⟨⟨step, eq⟩, _⟩
    change log = f.log ++ l.toList at eq
    subst log
    exact (continuation _ _ (h.complete hc done permitted progress step)).2

theorem exec_call {pos : LeanCFrontend.SrcPos} (hc : NotAsm ec)
    (next : Exec w.program w.environment f.log Q (.expr
      (invoking fn args ty ((fn :: args.toList).map RExpr.src)) ec k f.act stk f.mem)) :
    Exec w.program w.environment f.log Q
      (.expr (.src (.mk (.call fn args ty false) ty.ret .rvalue pos)) ec k f.act stk f.mem) := by
  have quiet : Quiet ⟨w.program, f.act⟩ f.mem (.src (.mk (.call fn args ty false) ty.ret .rvalue pos)) := by
    refine ⟨by simp [RExpr.touched, Reads], by intros; simp, ?_⟩
    intro _ _ _ plug
    cases plug
    exact inert_src (by intros; simp)
  refine quiet.execStep rfl hc ⟨_, _, _, _, .here, .unfold rfl⟩ ?_
  rintro t m' ⟨_, _, plug, red⟩
  cases plug
  cases red with
  | vmUnfold kids => simp [vmKids] at kids
  | unfold kids => simp [kidsOf] at kids; subst_vars; exact next

end LeanGen.VerifiedCCde.Preservation
