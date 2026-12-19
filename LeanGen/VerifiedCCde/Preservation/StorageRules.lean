import LeanGen.VerifiedCCde.Preservation.Selection

/-! Discharge the memory cases of expression preservation. Each operation
uses the generated projection and the object present in the current stack. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Cde (Region Ty Dim Suffix Field)
open CdeTop.Operations (Derives)
open Semantics (Fault)
variable {env : Dim.Env} {Γ : Atlas} {w : World} {lp : LP64 w} {base : Nat}
    {s t : Context} {P : Assertion} {ρ r : Region} {τ υ : Ty} {n : Dim}
    {R : Relation env} {st : ρ.denoteIn env}

abbrev Located (env : Dim.Env) (Γ : Atlas) (w : World) (ρ : Region)
    (st : ρ.denoteIn env) (t : Context) {α : Type} (V : Meaning α) : Meaning α :=
  fun f x => Valid env Γ w t f ∧ Stack env Γ w f.mem ρ st ∧ V f x

theorem Scope.locate {α : Type} {x : Except Fault α} {V : Meaning α} {o : Context}
    (ctx : Scope (memoryModel env Γ w lp base) R o P (ρ := ρ) st)
    (vis : Visible o t) (h : Evaluation w base P s t x V) :
    Evaluation w base P s t x (Located env Γ w ρ st t V) := by
  obtain ⟨le,code,app,run⟩ := h
  refine ⟨le,code,app,fun f pre tail cont stk => (run f pre tail cont stk).mono ?_⟩
  rintro a _ ⟨g,rfl,post,frame,val⟩
  refine ⟨g,rfl,post,frame,fun d keep => ?_⟩
  have prior := keep.restrict vis.size
  have valid : Valid env Γ w o d := ctx.valid g post d prior
  exact ⟨⟨by rw [← vis.layouts];exact valid.included,valid.program,valid.assigned⟩,
    ctx.live g post d prior,val _ keep⟩

theorem borrow_expression (path : Suffix r ρ)
    {x : (Source env).Exp ρ (.ptr τ r)} {a : Exp ρ (.ptr τ r)}
    (arg : Expression (memoryModel env Γ w lp base) R x a) :
    Expression (memoryModel env Γ w lp base) R
      (@Cde.borrow (Source env) _ _ _ path x) (@Cde.borrow backend _ _ _ path a) := by
  intro P s st ctx o t e vis ok
  obtain ⟨grow,step⟩ := arg st ctx vis ok
  refine ⟨grow,fun supply => (step supply).map (fun loc => path.location (types := .ofEnv env) loc) ?_⟩
  rintro f loc ⟨p,h,dt,addr⟩
  exact ⟨p,h.borrow path,dt,addr⟩

theorem load_expression (path : Suffix r ρ)
    {x : (Source env).Exp ρ (.ptr τ r)} {a : Exp ρ (.ptr τ r)}
    (arg : Expression (memoryModel env Γ w lp base) R x a) :
    Expression (memoryModel env Γ w lp base) R
      (@Cde.load (Source env) _ _ _ path x) (@Cde.load backend _ _ _ path a) := by
  intro P s st ctx o t e vis ok
  change (do load τ (← a.run) : Build Expr) o = _ at ok
  obtain ⟨d,u,first,last⟩ := bind_ok ok
  cases load_context last
  obtain ⟨grow,step⟩ := arg st ctx vis first
  refine ⟨grow,fun supply => (ctx.locate (vis.advance grow) (step supply)).map
    (fun loc => (path.location (types := .ofEnv env) loc).get st) ?_⟩
  rintro f loc ⟨_,live,p,h,dt,addr⟩
  obtain ⟨sz,object⟩ := (h.borrow path).contents live
  exact object.load lp addr last

theorem field_expression (sel : Field τ υ)
    {x : (Source env).Exp ρ (.ptr τ r)} {a : Exp ρ (.ptr τ r)}
    (arg : Expression (memoryModel env Γ w lp base) R x a) :
    Expression (memoryModel env Γ w lp base) R
      ((Source env).fieldAddr x sel) (backend.fieldAddr a sel) := by
  intro P s st ctx o t e vis ok
  change (do field (← a.run) sel.index : Build Expr) o = _ at ok
  obtain ⟨d,u,first,last⟩ := bind_ok ok
  cases (field_ok last).1
  obtain ⟨grow,step⟩ := arg st ctx vis first
  refine ⟨grow,fun supply => (ctx.locate (vis.advance grow) (step supply)).map
    (fieldRef (env := env) (r := r) sel) ?_⟩
  rintro f loc ⟨valid,_,p,h,dt,addr⟩
  obtain ⟨_,_,object⟩ := valid.located h
  obtain ⟨_,mb,ty,get,pos⟩ := object.select sel addr last valid
  obtain ⟨_,child⟩ := object.project sel ty get
  exact ⟨_,h.field sel ty get,child.target lp,pos⟩

theorem element_expression
    {x : (Source env).Exp ρ (.ptr (.array n τ) r)} {a : Exp ρ (.ptr (.array n τ) r)}
    {i : (Source env).Exp ρ (.fin n)} {b : Exp ρ (.fin n)}
    (arg : Expression (memoryModel env Γ w lp base) R x a)
    (idx : Expression (memoryModel env Γ w lp base) R i b) :
    Expression (memoryModel env Γ w lp base) R
      ((Source env).elementAddr x i) (backend.elementAddr a b) := by
  intro P s st ctx o t e vis ok
  change (do arrayElement τ (← a.run) (← b.run) : Build Expr) o = _ at ok
  obtain ⟨d,u,first,last⟩ := bind_ok ok
  obtain ⟨z,v,second,access⟩ := bind_ok last
  cases arrayElement_context access
  obtain ⟨l,ha⟩ := arg st ctx vis first
  obtain ⟨r,hb⟩ := idx st ctx (vis.advance l) second
  refine ⟨l.trans r,fun supply => (ha (supply.left r)).pair
    (ctx.locate (vis.advance (l.trans r)) (hb (supply.right l))) Semantics.elementLocation ?_⟩
  rintro f loc j ⟨p,h,dt,addr⟩ ⟨valid,_,index⟩
  obtain ⟨_,_,object⟩ := valid.located h
  obtain ⟨count,width,step,size,pos⟩ := object.row j addr index access valid
  exact ⟨_,h.element j step size,dt,pos⟩

theorem array_expression
    {x : (Source env).Exp ρ (.array n τ)} {a : Exp ρ (.array n τ)}
    {i : (Source env).Exp ρ (.fin n)} {b : Exp ρ (.fin n)}
    (other : ∀ k, τ ≠ .scalar k)
    (arg : Expression (memoryModel env Γ w lp base) R x a)
    (idx : Expression (memoryModel env Γ w lp base) R i b) :
    Expression (memoryModel env Γ w lp base) R
      ((Source env).arrayGet' x i) (backend.arrayGet' a b) := by
  intro P s st ctx o t e vis ok
  change (do load τ (← arrayElement τ (← a.run) (← b.run)) : Build Expr) o = _ at ok
  obtain ⟨d,u,first,last⟩ := bind_ok ok
  obtain ⟨z,v,second,rest⟩ := bind_ok last
  obtain ⟨q,m,access,ld⟩ := bind_ok rest
  cases arrayElement_context access
  cases load_context ld
  obtain ⟨l,ha⟩ := arg st ctx vis first
  obtain ⟨r,hb⟩ := idx st ctx (vis.advance l) second
  refine ⟨l.trans r,fun supply => (ha (supply.left r)).pair
    (ctx.locate (vis.advance (l.trans r)) (hb (supply.right l))) (fun xs j => xs[j]) ?_⟩
  rintro f xs j view ⟨valid,_,index⟩
  have arr : ∃ p sz, Points w f d p ∧ Contents env Γ w f.mem (.array n τ) xs p sz := by
    cases τ with
    | scalar k => exact (other k rfl).elim
    | _ => exact view
  obtain ⟨p,sz,addr,object⟩ := arr
  obtain ⟨count,width,step,size,pos⟩ := object.row j addr index access valid
  exact (object.index j step size).load lp pos ld

theorem memory_laws : ExpressionLaws (memoryModel env Γ w lp base) where
  pointer := material_pointer _ _
  array := array_expression
  borrow := borrow_expression
  load := load_expression
  field := field_expression
  element := element_expression

/-- All expressions in the derivation of a Cde kernel, including
memory access and nested short-circuit branches. -/
theorem expression_correct {a b} (d : Derives R (.exp ρ τ) a b) :
    Expression (memoryModel env Γ w lp base) R a b :=
  expression memory_laws d

end LeanGen.VerifiedCCde.Preservation
