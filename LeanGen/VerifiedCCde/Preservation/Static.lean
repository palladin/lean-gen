import LeanGen.VerifiedCCde.Preservation.Builds

/-! Every derivation preserves the declaration table, even on paths
where the Cde evaluator would stop before reaching the generated code. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Cde (Region Ty Dim)
open Storage (initializers Init)
open CdeTop.Operations (Derives Form)

def Static (_env : Dim.Env) : (q : Form) → q.denote target.toOperations → Prop
  | .exp _ _, b => Builds b.run
  | .stm _ _, b => Builds b.run
  | .init _ _, b => Builds (initializers b)
  | .call ρ ps k, b =>
    ∃ name gen, b = applyCall (σ := ρ) (r := k) name false ps gen ∧ Builds gen
  | .proc .., _ => True

structure Fixed {env : Dim.Env} (R : Relation env) : Prop where
  defined : Defined R
  bindings : ∀ {ρ t a b}, R.exp ρ t a b → Builds b.run

variable {env : Dim.Env} {R S : Relation env} {ρ : Region} {t : Ty}
    {s u : Context} {args : List Native.Actual}

theorem Fixed.bind (h : Fixed R) (a : (Source env).Exp ρ t) (e : Expr) :
    Fixed (R.bind a (⟨pure e⟩ : Exp ρ t)) := by
  refine ⟨h.defined,?_⟩
  intro _ _ _ _ bound
  cases bound with
  | here => exact .pure _
  | outer prev => exact h.bindings prev

theorem Formals.fixed (h : Formals env R s args S u) (prev : Fixed R) : Fixed S := by
  induction h with
  | nil => exact prev
  | scalar _ ih | array _ _ ih => exact ih (prev.bind _ _)

theorem Fixed.empty (env : Dim.Env) : Fixed (Preservation.empty env) :=
  ⟨fun h => False.elim h,fun h => False.elim h⟩

theorem Fixed.fromBindings {w : World} {base : Nat} {P : Assertion} {V : StorageRel env}
    (defined : Defined R) (given : Bindings w base P s V R) : Fixed R := by
  refine ⟨defined,?_⟩
  intro _ _ _ _ bound
  obtain ⟨_,_,_,gen,_⟩ := given bound
  rw [gen]
  exact .pure _

theorem Builds.numeric {a b : Build Expr} (l : Builds a) (r : Builds b)
    {k : Cde.Scalar} {op : LeanGen.Runtime.FloatOp} {other : Expr → Expr → Build Expr}
    (ok : ∀ x y, Builds (other x y)) :
    Builds (do
      let x ← a
      let y ← b
      if k.intType?.isNone then VerifiedCCde.floating k op x y else other x y) := by
  refine l.bind fun x => r.bind fun y => ?_
  split
  · exact .floating ..
  · exact ok _ _

theorem Builds.loaded (t : Ty) (a : Expr) : Builds (load t a) := expr load_context

theorem Builds.element (t : Ty) (a i : Expr) : Builds (arrayElement t a i) :=
  expr arrayElement_context

theorem Builds.field (a : Expr) (i : Nat) : Builds (VerifiedCCde.field a i) :=
  expr (fun h => (field_ok h).1)

theorem Fixed.next {u : Ty} {g : Exp ρ t → Stm ρ u} (h : Fixed R)
    (ih : ∀ {x : (Source env).Exp ρ t} {y : Exp ρ t}, Fixed (R.bind x y) →
      Static env (.stm ρ u) (g y)) (e : Expr) : Builds (g ⟨pure e⟩).run := by
  exact ih (x := fun _ => .error .outOfBounds) (y := ⟨pure e⟩)
    (h.bind (ρ := ρ) (t := t) (fun _ => .error .outOfBounds) e)

set_option maxHeartbeats 1100000 in
theorem static {q : Form} {a b} (d : Derives R q a b) : Fixed R → Static env q b := by
  induction d with
  | bound h => intro fixed; exact fixed.bindings h
  | lit | unit => intro _; exact Builds.pure _
  | neg _ ih | ofByte _ ih =>
    intro h
    exact Builds.bind (ih h) fun _ => .pure _
  | add _ _ l r | sub _ _ l r | mul _ _ l r | div _ _ l r =>
    intro h
    refine Builds.numeric (l h) (r h) ?_
    intro x y
    first | exact .pure _ | split <;> exact .pure _
  | equal _ _ l r | lt _ _ l r | gt _ _ l r =>
    intro h
    exact Builds.numeric (l h) (r h) (fun _ _ => .pure _)
  | mod _ _ l r | bitwise _ _ l r | indexDiv _ _ l r | indexMod _ _ l r
  | indexLt _ _ l r | indexEq _ _ l r =>
    intro h
    exact Builds.bind (l h) fun _ => Builds.bind (r h) fun _ => .pure _
  | math _ _ l r =>
    intro h
    exact Builds.bind (l h) fun _ => Builds.bind (r h) fun _ => .floating ..
  | convert _ ih => intro h; exact Builds.bind (ih h) fun _ => .convert ..
  | dim n => intro _; exact Builds.dim n
  | fin i => intro _; exact Builds.dim (.fixed i.val)
  | checkFin _ ih =>
    intro h
    exact Builds.bind (ih h) fun _ => (Builds.dim _).bind fun _ =>
      (Builds.ensure _).bind fun _ => .pure _
  | toUInt64 _ ih | borrow _ ih | weaken _ ih => intro h; exact ih h
  | sizeAdd _ _ _ l r m | sizeMul _ _ _ l r m =>
    intro h
    exact Builds.bind (l h) fun _ => Builds.bind (r h) fun _ =>
      Builds.bind (m h) fun _ => .bounded ..
  | distance _ _ l r =>
    intro h
    exact Builds.bind (l h) fun _ => Builds.bind (r h) fun _ =>
      (Builds.ensure _).bind fun _ => .pure _
  | and _ _ l r =>
    intro h
    exact Builds.bind (l h) fun _ => Builds.choice _ (r h) (.pure _)
  | or _ _ l r =>
    intro h
    exact Builds.bind (l h) fun _ => Builds.choice _ (.pure _) (r h)
  | cond _ _ _ test l r =>
    intro h
    exact Builds.bind (test h) fun _ => Builds.choice _ (l h) (r h)
  | check _ _ test val =>
    intro h
    exact Builds.bind (test h) fun _ => (Builds.ensure _).bind fun _ => val h
  | arrayGet _ _ l r =>
    intro h
    exact Builds.bind (l h) fun _ => Builds.bind (r h) fun _ =>
      (Builds.element ..).bind fun _ => .loaded ..
  | elementAddr _ _ l r =>
    intro h
    exact Builds.bind (l h) fun _ => Builds.bind (r h) fun _ => .element ..
  | fieldAddr _ _ ih => intro h; exact Builds.bind (ih h) fun _ => .field ..
  | load _ ih => intro h; exact Builds.bind (ih h) fun _ => .loaded ..
  | store _ _ l r =>
    intro h
    exact Builds.bind (l h) fun _ => (Builds.liftExcept _).bind fun _ =>
      Builds.bind (r h) fun _ => .store ..
  | seq _ _ l r => intro h; exact Builds.seq (l h) (r h)
  | if_ _ _ _ test l r =>
    intro h
    exact Builds.bind (test h) fun _ => Builds.branch _ (l h) (r h)
  | while_ _ _ test body => intro h; exact Builds.loop (test h) (body h)
  | ret _ ih => intro h; exact Builds.bind (ih h) fun _ => .emit _
  | @for_ R ρ a b x y f g _ _ _ l r next =>
    intro h
    exact Builds.counted (body := fun i => (g ⟨pure i⟩).run) (l h) (r h) (h.next (g := g) @next)
  | @forFin R ρ n f g _ next =>
    intro h
    exact Builds.counted (body := fun i => (g ⟨pure i⟩).run) (.pure (literal 0)) (.dim n) (h.next (g := g) @next)
  | @letL R ρ t u _ a b f g _ _ val next =>
    intro h
    exact Builds.bind (val h) fun _ => (Builds.snapshot _).bind fun e =>
      h.next (g := g) @next e
  | @newRef R ρ t u _ _ _ a b f g _ _ val next =>
    intro h
    exact Builds.bind (val h) fun _ => (Builds.declare ..).bind fun e =>
      h.next (g := g) @next (address e)
  | initValue _ ih => intro h; rw [Static,initializers]; exact Builds.bind (ih h) fun _ => .pure _
  | initLast _ ih =>
    intro h
    rw [Static,initializers]
    exact Builds.bind (ih h) fun x => (Builds.finish x).bind fun _ => .pure _
  | initCons _ _ hd tl =>
    intro h
    rw [Static,initializers]
    refine Builds.bind (hd h) fun x => (Builds.finish x).bind fun _ => Builds.bind (tl h) ?_
    intro tail
    cases tail with
    | fields => exact .pure _
    | object => exact .fail _
  | initArray _ ih =>
    intro h
    rw [Static,initializers]
    exact Builds.bind (Builds.ofFn fun i => Builds.bind (ih i h) Builds.finish) fun _ =>
      (Builds.liftExcept _).bind fun _ => .pure _
  | @newStorage R ρ t u _ _ _ a b f g _ _ val next =>
    intro h
    exact Builds.bind (Builds.bind (val h) fun obj => (Builds.finish obj).bind fun _ =>
      (Builds.declare ..).bind fun _ => .pure _) fun e =>
      h.next (g := g) @next e
  | invoke sym =>
    intro h
    obtain ⟨fn,eq⟩ := h.defined sym
    subst_vars
    exact ⟨fn.name,pure #[],rfl,Builds.pure _⟩
  | @baseArg _ σ k r ps f g x y _ _ hf hx =>
    intro h
    obtain ⟨name,gen,rfl,built⟩ := hf h
    exact ⟨name,(do return (← gen).push (← y.run)),rfl,
      built.bind fun _ => Builds.bind (hx h) fun _ => .pure _⟩
  | @arrayArg _ σ n k r ps f g x y _ _ hf hx =>
    intro h
    obtain ⟨name,gen,rfl,built⟩ := hf h
    exact ⟨name,(do return ((← gen).push (← dimension n)).push (← y.run)),rfl,
      built.bind fun _ => (Builds.dim n).bind fun _ => Builds.bind (hx h) fun _ => .pure _⟩
  | @callResult _ σ k a b _ ih =>
    intro h
    obtain ⟨name,gen,rfl,built⟩ := ih h
    change Builds (do let values ← gen; snapshot (callExpr name
      (.mk (scalar k) (values.toList.map (·.ty)) false true) values))
    exact built.bind fun _ => Builds.snapshot _
  | _ => intro _; trivial

end LeanGen.VerifiedCCde.Preservation
