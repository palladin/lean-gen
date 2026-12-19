import LeanGen.VerifiedCCde.Preservation.Cells
import LeanGen.VerifiedCCde.Preservation.Pair

/-! Execute a reduction with an arbitrary continuation. The reduction can update
memory, as required by a C assignment or initializer. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

variable {X : Ctx} {E : EnvSpec} {log : List Event} {m : Mem} {r : RExpr}
    {Q : State → Prop} {c : ExprCont} {k : Cont} {stk : List Frame}

theorem Quiet.execStep (h : Quiet X m r) (active : r.done = none) (hc : NotAsm c)
    (progress : ∃ t m', Move X m r t m')
    (next : ∀ t m', Move X m r t m' → Exec X.L E log Q (.expr t c k X.act stk m')) :
    Exec X.L E log Q (.expr r c k X.act stk m) := by
  obtain ⟨_, _, mv⟩ := progress
  refine .step ⟨_, h.step mv⟩ ?_ ?_
  · intro l s step
    exact (step_inert h.safe h.safeRet (reads_noConflict h.reads) active hc step).1
  · intro s step
    obtain ⟨_, p, y, t, m', hp, red, rfl⟩ :=
      step_inert h.safe h.safeRet (reads_noConflict h.reads) active hc step
    exact next _ _ ⟨p, y, hp, red⟩

theorem exec_assignment {lhs rhs : Expr}
    (exec : Exec X.L E log Q
      (.expr (.op (.assign lhs rhs) lhs.ty [.src lhs, .src rhs]) .discard k X.act stk m)) :
    Exec X.L E log Q (.stmt (assign lhs rhs) k X.act stk m) := by
  apply only_exprS.exec
  have quiet : Quiet X m (.src (value lhs.ty (.assign lhs rhs))) := by
    refine ⟨by simp [RExpr.touched, Reads], by intros; simp, ?_⟩
    intro _ _ _ plug
    cases plug
    exact inert_src (by intros; simp [value])
  refine quiet.execStep rfl notAsm_discard ⟨_, _, _, _, .here, .unfold rfl⟩ ?_
  rintro t m' ⟨_, _, plug, red⟩
  cases plug
  unfold value at red
  cases red with
  | vmUnfold kids => simp [vmKids] at kids
  | unfold kids => simp [kidsOf] at kids; subst_vars; exact exec

variable {w : World} {f : Store} {v : LocalVar} {b n al : Nat} {e : Expr}
    {x : Int} {α : Type} {out : Except Semantics.Fault α} {post : α → Config → Prop}

theorem Slot.initPrefix (h : Slot w f v b n al)
    (after : Runs w out post (.expr (.src e) (.init b 0 v.type) (.initRest b v.type [] k)
      f.act stk f.mem, f.log)) :
    Runs w out post (f.atStmt (.init v.name #[.store #[] e]) k stk) := by
  obtain ⟨kind, int, _, _⟩ := intTy_ty h.kind
  have scalar : holdsComp v.type.ty = false := by simp [int, holdsComp]
  apply Runs.of_exec
  refine Exec.det (.initS h.bound h.declared (.inl scalar)) ?_ ?_
  · intro _ _ step
    cases step with
    | initS bound decl => rw [h.bound] at bound; rw [h.declared] at decl; cases bound; cases decl; exact ⟨rfl, rfl⟩
    | initAgg _ decl agg => rw [h.declared] at decl; cases decl; simp [scalar] at agg
  have path : subobject w.program.target (w.program.comps f.act.unit) v.type
      (#[] : Array SubobjectStep).toList = some (0, v.type) := rfl
  refine Exec.det (.initStore path (by simp [int])) ?_ ?_
  · intro _ _ step
    cases step with
    | initStore sub => rw [path] at sub; cases sub; exact ⟨rfl, rfl⟩
    | initStoreBF sub => simp [bfSubobject] at sub
  exact .done after

theorem Slot.initFinish {fp : Footprint} (h : Slot w f v b n al)
    (after : Runs w out post ((f.write b n x).atStmt .null k stk)) :
    Runs w out post (.expr (.val (.int x) fp) (.init b 0 v.type) (.initRest b v.type [] k)
      f.act stk f.mem, f.log) := by
  obtain ⟨kind, int, _, _⟩ := intTy_ty h.kind
  apply Runs.of_exec
  refine Exec.det (.initV h.access h.plain (initialise_cell h.cell x)) ?_
    (Exec.det .initNil (by intro _ _ step; cases step <;> simp_all) (.done after))
  intro _ _ step
  cases step
  case initV =>
    rename_i access _ write
    rw [h.access] at access
    cases access
    exact ⟨rfl, by rw [initialise_cell_inv h.cell write]⟩
  case initUB =>
    rename_i access impossible
    rw [h.access] at access
    cases access
    exact (impossible ⟨_, initialise_cell h.cell x⟩).elim
  all_goals first | (exfalso; val_generic) | simp_all [holdsComp]

/-- Initializers may compute a conditional or nested expression. The C
machine first resolves the designator, then stores the computed value. -/
theorem Slot.initComputed (h : Slot w f v b n al) (he : Computes w f e x)
    (after : Runs w out post ((f.write b n x).atStmt .null k stk)) :
    Runs w out post (f.atStmt (.init v.name #[.store #[] e]) k stk) := by
  apply h.initPrefix
  apply Runs.of_exec
  refine (he.exec notAsm_init).bind ?_
  rintro _ ⟨_, ⟨fp, rfl⟩, rfl⟩
  exact .done (h.initFinish after)

end LeanGen.VerifiedCCde.Preservation
