import LeanGen.VerifiedCCde.Preservation.LoopSetup

/-! The counted-loop proof covers ordinary and finite indices with the same generated C loop. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Cde (Region Ty Dim)
open Semantics (Fault)
open CdeTop.Operations (Derives)
variable {env : Dim.Env} {R : Relation env} {ρ : Region} {t : Ty}

structure Endpoint (R : Relation env) (ρ : Region)
    (x : ρ.denoteIn env → Except Fault Nat) (gen : Build Expr) : Prop where
  shape : Fixed R → Builds gen
  expr : ∀ {M Γ s u names P a}, Domain M Γ ρ R s names P → gen s = .ok (a,u) →
    Span M names s u → ∀ st, Evaluation M.world M.base (HoldsState env M Γ ρ P st)
      s u (x st) (sizesAt M.world a)

theorem Endpoint.index {a b} (d : Derives R (.exp ρ .index) a b) :
    Endpoint R ρ a b.run :=
  ⟨fun h => static d h,fun dom => dom.expression d⟩

theorem Endpoint.zero : Endpoint R ρ (fun _ => .ok 0) (pure (literal 0)) := by
  refine ⟨fun _ => .pure _,?_⟩
  intro _ _ _ _ _ _ _ _ code _ _
  obtain ⟨rfl,rfl⟩ := pure_ok code
  exact .immediate (fun _ _ _ _ => .literal (by decide))

theorem Endpoint.bound (n : Dim) :
    Endpoint R ρ (fun _ => .ok (n.eval env)) (dimension n) := by
  refine ⟨fun _ => .dim _,?_⟩
  intro _ _ _ _ _ _ _ dom code _ _
  obtain ⟨rfl,val⟩ := dimension_ok dom.dims (.refl _) code
  exact .immediate (fun f pre => val f pre.1)

theorem Statement.counted {lo hi : ρ.denoteIn env → Except Fault Nat} {left right : Build Expr}
    {f : (Source env).Exp ρ t → (Source env).Stm ρ .unit} {g : Exp ρ t → Stm ρ .unit}
    (l : Endpoint R ρ lo left) (r : Endpoint R ρ hi right)
    (body : ∀ {x y}, Derives (R.bind x y) (.stm ρ .unit) (f x) (g y))
    (ih : ∀ {x y}, Statement (R.bind x y) (f x) (g y))
    (step : Nat → Action (ρ.denoteIn env))
    (arg : ∀ h, (∃ st, hi st = .ok h) → ∀ j, j < h → ∃ x : t.denoteIn env,
      step j = f (fun _ => .ok x) ∧
      ∀ w Γ z e, SizeValue w z e j → MeaningOf env Γ w t z e x) :
    Statement R (ρ := ρ) (t := .unit) (runCounted lo hi step)
      ⟨VerifiedCCde.counted left right (fun i => (g ⟨pure i⟩).run)⟩ := by
  intro M Γ s last names P dom code space _
  obtain ⟨a,c,m,b,d,n,e,first,al,other,ar,work,out⟩ := counted_ok (lo := left) (hi := right)
    (body := fun i => (g ⟨pure i⟩).run) code
  let i := localVar c word m false
  let stop := localVar d b.ty n false
  let u := initialized c i a
  let v := initialized d stop b
  let block := withIncrement e.block (varExpr i)
  have lower := l.shape dom.fixed first
  have cursor : Growth c u := .declare rfl _
  have upper := r.shape dom.fixed other
  have limit : Growth d v := .declare rfl _
  have gen : Growth (inner v) e :=
    static body (dom.fixed.bind (fun _ => .error .outOfBounds) (read (varExpr i))) work
  have nested := space.left (Extends.emit out).growth
  have outside := nested.left gen.restore
  have before := lower.trans cursor
  have full := (before.trans upper).trans limit
  have endApp : Appends v last [loopStmt i stop block] := by
    exact (emit_ok out : Appends (restored v e) last _)
  have emittedLast : Appends d last [initSlot stop b,loopStmt i stop block] :=
    (Appends.init d stop #[.store #[] b]).trans
      endApp
  rw [(((lower.appended.trans (Appends.init c i #[.store #[] a])).trans upper.appended).trans
    emittedLast).emitted]
  refine dom.startLoop (a := a) (b := b) (block := block)
    (l.expr dom first (((outside.left limit).left upper).left cursor)) rfl al
    (r.expr (dom.advance before) other ((outside.left limit).right before)) rfl ar lower upper outside ?_
  intro ib sb low high cells valid
  refine Command.countedBlock (fun _ => HoldsState env M Γ ρ P) block ?_ (fun _ _ _ _ _ pre _ => pre)
  intro j _ lt
  obtain ⟨x,eq,size⟩ := arg high valid j lt
  rw [eq]
  exact Statement.iteration (t := t) dom full cells lt x
    (fun z => size M.world Γ z _) body ih work (nested.right full)

theorem Statement.for_ {a b x y}
    {f : (Source env).Exp ρ .index → (Source env).Stm ρ .unit} {g : Exp ρ .index → Stm ρ .unit}
    (l : Derives R (.exp ρ .index) a x) (r : Derives R (.exp ρ .index) b y)
    (body : ∀ {i j}, Derives (R.bind i j) (.stm ρ .unit) (f i) (g j))
    (ih : ∀ {i j}, Statement (R.bind i j) (f i) (g j)) :
    Statement R ((Source env).for_ a b f) (backend.for_ x y g) :=
  Statement.counted (f := f) (g := g) (t := .index) (.index l) (.index r) @body @ih (fun i => f (fun _ => .ok i))
    (fun _ _ j _ => ⟨j,rfl,fun _ _ _ _ val => val⟩)

theorem Statement.forFin {n : Dim}
    {f : (Source env).Exp ρ (.fin n) → (Source env).Stm ρ .unit} {g : Exp ρ (.fin n) → Stm ρ .unit}
    (body : ∀ {i j}, Derives (R.bind i j) (.stm ρ .unit) (f i) (g j))
    (ih : ∀ {i j}, Statement (R.bind i j) (f i) (g j)) :
    Statement R ((Source env).forFin n f) (backend.forFin n g) := by
  have run := Statement.counted (R := R) (ρ := ρ) (t := .fin n) (f := f) (g := g)
    .zero (.bound n) @body @ih (finiteStep (n.eval env) (fun i => f (fun _ => .ok i))) (by
      rintro _ ⟨_,eq⟩ j lt
      cases eq
      exact ⟨⟨j,lt⟩,funext (fun _ => dite_eq_left lt), fun _ _ _ _ val => val⟩)
  exact run

end LeanGen.VerifiedCCde.Preservation
