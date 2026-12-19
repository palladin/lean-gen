import LeanGen.VerifiedCCde.Effects.Iteration

/-! Half-open and finite-index loops share the same C cursor and endpoint proof. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Effects
open LeanGen.Effects Preservation LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic
open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)

variable {E : Family} {S H : Type} {host : Host E H} {rel : S → H → Prop}
    {env : Dim.Env} {R : Relation env} {ρ : Region} {t : Ty}
open Semantics (Fault)

private def runLoop (lo hi : ρ.denoteIn env → Except Fault Nat)
    (step : Nat → LeanGen.Effects.Stmt E S env ρ .unit) : LeanGen.Effects.Stmt E S env ρ .unit :=
  fun s => do
    let low ← Computation.lift (lo s.1)
    let high ← Computation.lift (hi s.1)
    Semantics.loop step low (high - low) s

private theorem Valid.counted {lo hi : ρ.denoteIn env → Except Fault Nat} {left right : Build Expr}
    {f : (Source env).Exp ρ t → LeanGen.Effects.Stmt E S env ρ .unit} {g : Exp ρ t → Stm ρ .unit}
    (l : Endpoint R ρ lo left) (r : Endpoint R ρ hi right)
    (ih : ∀ {x y}, Valid host rel (R.bind x y) (f x) (g y))
    (step : Nat → LeanGen.Effects.Stmt E S env ρ .unit)
    (arg : ∀ h, (∃ st, hi st = .ok h) → ∀ j, j < h → ∃ x : t.denoteIn env,
      step j = f (fun _ => .ok x) ∧
      ∀ w Γ z e, SizeValue w z e j → MeaningOf env Γ w t z e x) :
    Valid host rel R (ρ := ρ) (t := .unit) (runLoop lo hi step)
      ⟨VerifiedCCde.counted left right (fun i => (g ⟨pure i⟩).run)⟩ := by
  constructor
  · intro fixed
    exact Builds.counted (body := fun i => (g ⟨pure i⟩).run) (l.shape fixed) (r.shape fixed)
      fun i => ih.growth (fixed.bind (fun _ => .error .outOfBounds) i)
  intro M Γ s last names P svc dom code space _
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
    ih.growth (dom.fixed.bind (fun _ => .error .outOfBounds) (read (varExpr i))) work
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
  have up := before.trans upper
  have lowerExpr := l.expr dom first (((outside.left limit).left upper).left cursor)
  have upperExpr := r.expr (dom.advance before) other ((outside.left limit).right before)
  have ii : InRange c.locals.size u.locals.size i.name :=
    ⟨_,Nat.le_refl _,by simp [u,initialized,declared],rfl⟩
  have jj : InRange d.locals.size v.locals.size stop.name :=
    ⟨_,Nat.le_refl _,by simp [v,initialized,declared],rfl⟩
  have cursorArea := ((outside.left limit).left upper).right lower
  intro st h z related start pre tail k stk
  have lowerVal := lowerExpr st
  have upperVal := upperExpr st
  simp only [List.append_assoc,List.cons_append,List.nil_append,runLoop]
  refine Evaluation.before (g := fun low => do
    let high ← Computation.lift (hi st)
    Semantics.loop step low (high - low) (st,h)) lowerVal pre ?_
  intro low g _ preI _ lv
  obtain ⟨ib,loI,slot,postI⟩ := (dom.advance lower).counter (a := a) (l := m)
    (by rw [lv.type]; exact cursorArea) (by rw [lv.type]; exact al) preI lv
  rw [lv.type] at slot
  apply Checks.of_exec
  refine exec_nullSeq (.done (Checks.pre (fun _ => slot.initComputed lv.val) ?_))
  refine Evaluation.before (g := fun high => Semantics.loop step low (high - low) (st,h))
    upperVal postI ?_
  intro high dest eq preStop keep hv
  have saved := keep.cell ii.prior (slot.writeSize lv.fits)
  have finalDom := dom.advance up
  obtain ⟨sb,loStop,lastSlot,postStop⟩ := finalDom.counter (outside.right up) ar preStop hv
  have fresh := finalDom.fresh (v := stop) preStop.1 rfl loStop lastSlot.bound
  have ne : sb ≠ ib := by
    rintro rfl
    exact fresh (.inr ⟨_,ii.prior.mono upper.size,saved.bound⟩)
  have ids : LoopCells M s v i stop ib sb :=
    ⟨ii.enlarge lower.size (upper.trans limit).size,
      jj.enlarge up.size (Nat.le_refl _),loI,loStop⟩
  apply Checks.of_exec
  refine exec_nullSeq (.done (Checks.pre (fun _ => lastSlot.initComputed hv.val) ?_))
  apply Checks.of_exec
  refine exec_nullSeq (.done (Effects.counted (I := HoldsState env M Γ ρ P) (block := block)
    (hi := high) step ?_ low st h z related _ postStop
    ⟨ne,saved.frame ne.symm,lastSlot.writeSize hv.fits,rfl,hv.type,lv.fits,hv.fits⟩ _ _))
  intro j lt
  obtain ⟨x,eq,size⟩ := arg high ⟨st,eq⟩ j lt
  rw [eq]
  exact Valid.iteration (t := t) dom full ids lt x
    (fun z => size M.world Γ z _) ih work (nested.right full) svc

theorem Valid.for_ {a b x y}
    {f : (Source env).Exp ρ .index → LeanGen.Effects.Stmt E S env ρ .unit}
    {g : Exp ρ .index → Stm ρ .unit}
    (l : Derives R (.exp ρ .index) a x) (r : Derives R (.exp ρ .index) b y)
    (ih : ∀ {i j}, Valid host rel (R.bind i j) (f i) (g j)) :
    Valid host rel R ((evaluator E S env).for_ a b f) (backend.for_ x y g) :=
  Valid.counted (f := f) (g := g) (t := .index) (.index l) (.index r) @ih (fun i => f (fun _ => .ok i))
    (fun _ _ j _ => ⟨j,rfl,fun _ _ _ _ val => val⟩)

theorem Valid.forFin {n : Dim}
    {f : (Source env).Exp ρ (.fin n) → LeanGen.Effects.Stmt E S env ρ .unit}
    {g : Exp ρ (.fin n) → Stm ρ .unit}
    (ih : ∀ {i j}, Valid host rel (R.bind i j) (f i) (g j)) :
    Valid host rel R ((evaluator E S env).forFin n f) (backend.forFin n g) := by
  have run := Valid.counted (R := R) (ρ := ρ) (t := .fin n) (f := f) (g := g)
    .zero (.bound n) @ih (fun j st => if lt : j < n.eval env then f (fun _ => .ok ⟨j,lt⟩) st
      else Computation.lift (.error .outOfBounds)) (by
      rintro _ ⟨_,eq⟩ j lt
      cases eq
      exact ⟨⟨j,lt⟩,funext (fun _ => dite_eq_left lt), fun _ _ _ _ val => val⟩)
  exact run

end LeanGen.VerifiedCCde.Effects
