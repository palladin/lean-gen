import LeanGen.VerifiedCCde.Effects.Statement

/-! Composition at the boundary between Cde expressions and the host.
Each argument uses the ordinary expression proof. The result cell is
private to the continuation and survives later calls and local writes. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Effects
open LeanGen.Effects Preservation LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic
open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)

variable {E : Family} {S H : Type} {src : Handler E S} {host : Host E H} {rel : S → H → Prop}
    {env : Dim.Env} {R : Relation env} {ρ : Region} {t : Ty}

    {ps : List Cde.Scalar} {xs : Operands (Source env) ρ ps} {ys : Operands backend ρ ps}

private theorem ArgumentsBuilt.growth (args : ArgumentsBuilt R ρ xs ys) (fixed : Fixed R) :
    Builds (buildArgs ys) := by
  induction args with
  | nil => exact Builds.pure _
  | cons d _ ih =>
    rw [buildArgs]
    exact Builds.bind (static d fixed) fun _ => ih.bind fun _ => Builds.pure _

private theorem ArgumentsBuilt.evaluate {M : Session} {P : Assertion} {Γ : Atlas}
    {s d : Context} {names : List String} {es : List Expr}
    (args : ArgumentsBuilt R ρ xs ys) (dom : Domain M Γ ρ R s names P)
    (code : buildArgs ys s = .ok (es,d)) (space : Span M names s d) (st : ρ.denoteIn env) :
    Evaluation M.world M.base (HoldsState env M Γ ρ P st) s d
      (evalArgs (env := env) (σ := ρ) st xs) (fun f => ActualArgs M.world f es) := by
  induction args generalizing s d es with
  | nil =>
    rw [buildArgs] at code
    obtain ⟨rfl,rfl⟩ := pure_ok code
    exact Evaluation.immediate fun _ _ _ _ => ActualArgs.nil
  | cons head rest ih =>
    rw [buildArgs] at code
    obtain ⟨e,m,first,code⟩ := bind_ok code
    obtain ⟨tail,_,others,last⟩ := bind_ok code
    obtain ⟨rfl,rfl⟩ := pure_ok last
    have grow : Growth s m := static head dom.fixed first
    have left := dom.expression head first (space.left (rest.growth dom.fixed others)) st
    have right := ih (dom.advance grow) others (space.right grow)
    rw [evalArgs]
    exact left.pair right Args.cons fun _ _ _ l r => ActualArgs.cons l r

private theorem bind_reply {s : Context} {M : Session} {P : Assertion} {Γ : Atlas}
    {names : List String} {id : Nat} {steps : Array InitStep} {k : Cde.Scalar}
    (dom : Domain M Γ ρ R s names P) (v : LocalVar)
    (name : v.name = s!"v{s.locals.size}") (lo : M.base ≤ id)
    (prior : PriorName (declared s v steps).locals.size v.name) (r : k.denote) :
    Domain M Γ ρ (R.bind (σ := ρ) (t := .scalar k) (fun _ => .ok r) ⟨pure (read (varExpr v))⟩)
      (declared s v steps) names (fun z => P z ∧ Contains M.world z v id k r) := by
  let J := fun z => Contains M.world z v id k r
  have saved : Domain M Γ ρ R (declared s v steps) names (fun z => P z ∧ J z) := by
    apply (dom.advance (Growth.declare name _)).enrich _
    · rintro _ _ _ ⟨ty,n,h,cell⟩ eq
      exact ⟨ty,n,h,eq.cell prior cell⟩
    · rintro f pre ⟨ty,n,h,cell⟩ r p hit off bs
      refine ⟨ty,n,h,cell.other ?_ off bs⟩
      intro eq
      exact dom.fresh pre name lo cell.bound (eq.symm ▸ dom.roots f pre hit)
  apply saved.bind (r := ρ) (t := .scalar k)
  rintro z ⟨_,ty,n,h,cell⟩ dest keep
  exact Contains.value (b := id) ⟨ty,n,h,keep.cell prior cell⟩

private theorem builds_import (name : String) (ty : FunType) : Builds (requireFunction name ty) := by
  intro s val t code
  rw [requireFunction_eq] at code
  cases code
  exact (Extends.importing ..).growth

/-- Discard the C void expression and continue in the updated handler state. -/
theorem Valid.emit (agree : HandlersAgree src host.handle rel) (op : E ps .unit)
    (args : ArgumentsBuilt R ρ xs ys) :
    Valid host rel R ((perform env src).emit op xs) ((lower host.sig).emit op ys) := by
  constructor
  · intro fixed
    exact (args.growth fixed).bind fun _ =>
      (builds_import _ _).bind fun _ => Builds.emit _
  intro M Γ s last names P svc dom code space _ st h i hi start pre tail k stk
  dsimp only [lower] at code
  obtain ⟨es,d,make,rest⟩ := bind_ok code
  obtain ⟨_,_,imported,stmt⟩ := bind_ok rest
  rw [requireFunction_eq] at imported
  cases imported
  let name := host.sig.name op
  let ty := prototype ps none
  let p := importing d name ty
  have before := args.growth dom.fixed make
  have imp : Growth d p := (Extends.importing ..).growth
  have final := (Extends.emit stmt).growth
  have vals := args.evaluate dom make (space.left (imp.trans final)) st
  have app : Appends d p [] := by simp [Appends,p,importing]; split <;> rfl
  rw [(vals.appended.trans (app.trans (emit_ok stmt))).emitted, List.append_assoc,
    List.nil_append, List.singleton_append]
  refine Evaluation.before (g := fun a =>
    Computation.record (Event.mk (result := none) op a (src op a h).1)
      (pure ((),st,(src op a h).2))) vals pre ?_
  intro a z _ entry _ actual
  obtain ⟨bits,rfl,call⟩ := actual.callArgs M.lp
  have here := dom.advance (before.trans imp)
  have work := here.workspace.working z entry.1
  have used := (space.left final).covers.uses _ (Uses.importing d name ty)
  obtain ⟨home,link⟩ := svc none op used z work bits i
  obtain ⟨equal,related⟩ := agree op (decode bits) h i hi
  rw [← equal] at link
  have ok := ((here.state st).resume (Nat.le_refl _) entry (link.restores work.act.memory)).1
  apply Checks.of_exec
  refine exec_nullSeq (only_exprS.exec (.done (invoke link call equal.symm notAsm_discard ?_)))
  intro fp
  apply Checks.of_exec
  exact only_discardV.exec (.done (Checks.ok ⟨related,_,rfl,ok⟩))

/-- A scalar call initializes one fresh local before executing its continuation. -/
theorem Valid.call (agree : HandlersAgree src host.handle rel) {r : Cde.Scalar} (op : E ps (.scalar r))
    {f : (Source env).Exp ρ (.scalar r) → LeanGen.Effects.Stmt E S env ρ t}
    {g : Exp ρ (.scalar r) → Stm ρ t}
    (args : ArgumentsBuilt R ρ xs ys)
    (ih : ∀ {x y}, Valid host rel (R.bind x y) (f x) (g y)) :
    Valid host rel R ((perform env src).call op xs f) ((lower host.sig).call op ys g) := by
  constructor
  · intro fixed
    exact (args.growth fixed).bind fun _ => (builds_import _ _).bind fun _ =>
      (Builds.snapshot _).bind fun v =>
        ih.growth (fixed.bind (fun _ => .error .outOfBounds) v)
  intro M Γ s last names P svc dom code space res st h i hi start pre tail k stk
  dsimp only [lower] at code
  obtain ⟨es,d,make,rest⟩ := bind_ok code
  obtain ⟨_,_,imported,rest⟩ := bind_ok rest
  rw [requireFunction_eq] at imported
  cases imported
  obtain ⟨_,_,snap,body⟩ := bind_ok rest
  obtain ⟨al,align,rfl,rfl⟩ := snapshot_ok snap
  let name := host.sig.name op
  let ty := prototype ps (some r)
  let p := importing d name ty
  let v := localVar p (scalar r) al false
  let e := callExpr name ty es.toArray
  let j := initialized p v e
  have plain : PlainLocal v := PlainLocal.of_alignment (ty := scalar r) (by
    cases r with
    | int i => cases i <;> apply decide_eq_true <;> rfl
    | _ => apply decide_eq_true; rfl) align
  have before := args.growth dom.fixed make
  have imp : Growth d p := (Extends.importing ..).growth
  have idx : v.name = s!"v{p.locals.size}" := rfl
  have init : Growth p j := Growth.declare idx _
  have after : Growth j last :=
    ih.growth (dom.fixed.bind (fun _ => .error .outOfBounds) (read (varExpr v))) body
  have vals := args.evaluate dom make ((space.left after).left (imp.trans init)) st
  have app : Appends d j [.init v.name #[.store #[] e]] := by
    simp [Appends,j,initialized,declared,p,importing]; split <;> rfl
  rw [(vals.appended.trans (app.trans after.appended)).emitted, List.append_assoc,
    List.append_assoc,List.singleton_append]
  refine Evaluation.before (g := fun a =>
    (f (fun _ => .ok (src op a h).1) (st,(src op a h).2)).record
      (Event.mk (result := some r) op a (src op a h).1)) vals pre ?_
  intro a z _ entry _ actual
  obtain ⟨bits,rfl,call⟩ := actual.callArgs M.lp
  have here := dom.advance (before.trans imp)
  obtain ⟨mem,decl,prior⟩ := ((space.left after).right (before.trans imp)).fresh idx
  obtain ⟨id,active⟩ := here.workspace.slots z entry.1 _ mem
  have work := here.workspace.working z entry.1
  have slot := (active.auto M.lp plain (work.declared decl)).scalarSlot (r := r) M.lp rfl
  have used := (space.left (init.trans after)).covers.uses _ (Uses.importing d name ty)
  obtain ⟨home,link⟩ := svc (some r) op used z work bits i
  obtain ⟨equal,related⟩ := agree op (decode bits) h i hi
  rw [← equal] at link
  let reply := (src op (decode bits) h).1
  let z' := received M.world z home name bits (some r) reply
  have ok := ((here.state st).resume (Nat.le_refl _) entry (link.restores work.act.memory)).1
  have fresh := here.fresh ok.1 idx active.1 slot.bound
  have post := here.writeFresh ok active.1 fresh (bytes r) (r.toBits reply)
  have saved := bind_reply (k := r) here v idx active.1 prior reply
  have cell : Slot M.world z' v id (bytes r) (bytes r) := { slot with cell := slot.cell }
  have wrote := cell.writeScalar rfl (Represents.bits (k := r) reply)
  apply Checks.of_exec
  refine exec_nullSeq (.done (Checks.pre (fun _ => slot.initPrefix) ?_))
  refine invoke link call equal.symm notAsm_init ?_
  intro fp
  refine Checks.pre (fun _ => cell.initFinish (fp := fp.settleCall) (x := r.toBits reply)
    (k := .seq (emitted j last ++ tail) k) (stk := stk)) ?_
  exact (ih.runs svc saved body (space.right ((before.trans imp).trans init)) res st _ _ related
    _ ⟨⟨post.1,wrote⟩,post.2⟩ tail k stk).mono fun _ _ _ result =>
      ⟨result.1,completion.weaken (env := env) (ρ := ρ) res
        (fun _ _ h => ⟨h.1.1,h.2⟩) result.2⟩

end LeanGen.VerifiedCCde.Effects
