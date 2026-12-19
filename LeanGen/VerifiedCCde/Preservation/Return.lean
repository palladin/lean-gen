import LeanGen.VerifiedCCde.Preservation.FunctionTable
import LeanGen.VerifiedCCde.Preservation.Kernel

/-! A direct return of an arbitrary Cde expression. The generated prelude
can allocate locals, call the runtime and fail a check. The input cells,
buffers and the function's declaration table are preserved throughout. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open CdeTop.Operations (Derives)
open Semantics (Fault)
variable {env : Cde.Dim.Env} {R : Relation env} {s t u : Context}
    {r : Cde.Scalar} {args : List Native.Actual} {f root : Store} {w : World} {base : Nat}
    {a : (Source env).Exp .empty (.scalar r)} {b : Exp .empty (.scalar r)}

theorem Formals.start (h : Formals env (empty env) {} args R s) {m : Model env}
    (given : Supplied m.base root 0 args)
    (valid : ∀ g : Store, g.act.unit = root.act.unit → m.valid s g) :
    Scope m R s (Start m.world m.base root s.locals.size) (ρ := .empty) () :=
  h.scope (fun _ pre => pre.2.supplied given)
    (fun _ pre g keep => valid g (keep.unit.trans pre.2.unit))

theorem Formals.initial (h : Formals env (empty env) {} args R s) :
    ParameterNames s ∧ s.locals = #[] ∧ inner s = s := by
  refine ⟨h.names (by simp [ParameterNames]),h.locals,?_⟩
  have empty : s.block = {} := h.block
  unfold inner
  rw [← empty]

theorem Extends.expressionBlock (h : Extends (inner s) t)
    (lp : LP64 w) (host : Runtime w base root u) (work : Activation base root)
    (table : Table root t) (uses : ∀ name, Uses t name → Uses u name) :
    ∃ a m bs, ∃ P : Assertion, AllocLocals w.program root.act root.mem t.block.names.toList a m bs ∧
      P (⟨a,m,root.log⟩ : Store) ∧ (∀ g, P g → Keeps base s.locals.size root g) ∧
      Supply w base P (inner s) t := by
  obtain ⟨act,mem,ids,alloc,post,keep,occ,_⟩ := (h.declarations table).allocate lp (Working.start work) h.captured
  let P := enterScope w base (Start w base root s.locals.size) t.block.names.toList ids
  have frame := (Start.workspace (w := w) (root := root) (base := base) (cut := s.locals.size)).nested
    ids t.block.names.toList
  refine ⟨act,mem,ids,P,alloc,⟨⟨post,keep⟩,occ⟩,fun _ h => h.1.2,?_⟩
  exact frame.supply lp host (Nat.le_refl _) ⟨by simp [Older,inner],table,uses,fun _ _ => by simp⟩

theorem Expression.returning {m : Model env} (proof : Expression m R a b)
    (argsOk : Formals env (empty env) {} args R s)
    (generated : (backend.ret b).run s = .ok ((),u))
    (body : root.act.body = functionBody u) (actual : Supplied m.base root 0 args)
    (valid : ∀ g : Store, g.act.unit = root.act.unit → m.valid s g)
    (entry : Activation m.base root) (host : Runtime m.world m.base root u) :
    BodyRuns m.world (functionBody u) root (a ()) r id (fun _ f => Inputs f 0 args) := by
  change (do emit (.ret (some (← b.run))) : Build Unit) s = _ at generated
  obtain ⟨e,d,built,ret⟩ := bind_ok generated
  have ctx := argsOk.start (m := m) actual valid
  obtain ⟨params,none,innerEq⟩ := argsOk.initial
  have first := (proof () ctx (Visible.refl _) built).1
  have last := Extends.emit ret
  have table := (first.trans last).table none params body
  have capture : Extends (inner s) d := innerEq.symm ▸ first
  obtain ⟨act,mem,bs,P,alloc,inv,stable,supply⟩ := capture.expressionBlock m.target host
    entry (table.restrict last.locals) last.uses
  have scope : Scope m R s P (ρ := .empty) () :=
    argsOk.scope (fun g h => (stable g h).supplied actual)
      (fun f h g keep => valid g (keep.unit.trans (stable f h).unit))
  rw [innerEq] at supply
  have run := (proof () scope (Visible.refl _) built).2 supply
  intro cont stk
  apply Runs.of_exec
  rw [← show u.block.stmt = (functionBody u).body from rfl]
  unfold Block.stmt
  rw [emit_names ret]
  refine exec_block alloc (.done ?_)
  obtain ⟨_,code,app,exec⟩ := run
  have eq : u.block.statements.toList = code ++ [.ret (some e)] := by
    have start : s.block = {} := argsOk.block
    simpa [Appends,start] using app.trans (emit_ok ret)
  rw [eq]
  refine (exec _ inv _ _ _).after ?_
  rintro x _ ⟨g,rfl,post,_,val⟩
  obtain ⟨z,rep,ev⟩ := ScalarValue.evaluates val.now
  change Runs m.world (.ok x) (finished r (fun _ f => Inputs f 0 args) id cont stk) _
  apply Runs.of_exec
  exact exec_nullSeq (.done (ev.ret (Runs.ok ⟨g,z,bs,rep,((stable g post).supplied actual).inputs,rfl⟩)))

end LeanGen.VerifiedCCde.Preservation
