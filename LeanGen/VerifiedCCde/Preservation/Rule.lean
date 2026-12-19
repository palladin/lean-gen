import LeanGen.VerifiedCCde.Preservation.Supply

/-! Compositional correctness of a Cde expression at a fixed source state.
A rule is independent of the order in which earlier operands were built. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Semantics (Fault)

/-- The data an expression can refer to across builder block boundaries. -/
structure Visible (origin s : Context) : Prop where
  dimensions : s.dimensions = origin.dimensions
  size : origin.locals.size ≤ s.locals.size
  layouts : origin.composites = s.composites

def Rule {α : Type} (w : World) (base : Nat) (P : Assertion) (origin : Context)
    (x : Except Fault α) (gen : Build Expr) (V : ValueRel α) : Prop :=
  ∀ {s t e}, Visible origin s → gen s = .ok (e,t) →
    Extends s t ∧ (Supply w base P s t → Evaluation w base P s t x (fun f => V f e))

variable {α β γ : Type} {w : World} {base : Nat} {P : Assertion} {o s t u : Context}
    {x : Except Fault α} {y : Except Fault β} {a b : Build Expr}
    {V : ValueRel α} {W : ValueRel β} {Z : ValueRel γ}

theorem Visible.refl (s : Context) : Visible s s :=
  ⟨rfl, Nat.le_refl _, rfl⟩

theorem Visible.trans (h : Visible o s) (k : Visible s t) : Visible o t :=
  ⟨k.dimensions.trans h.dimensions, Nat.le_trans h.size k.size, h.layouts.trans k.layouts⟩

theorem Visible.advance (h : Visible o s) (k : Extends s t) : Visible o t :=
  h.trans ⟨k.dimensions, k.size, k.composites⟩

theorem Visible.inner (h : Visible o s) : Visible o (Preservation.inner s) :=
  ⟨h.dimensions, h.size, h.layouts⟩

theorem Rule.advance (l : Rule w base P o x a V) (visible : Visible o s) :
    Rule w base P s x a V := fun h ok => l (visible.trans h) ok

theorem Rule.immediate {v : α} {e : Expr}
    (h : ∀ f, P f → Durable base o (fun g => V g e) f v) :
    Rule w base P o (.ok v) (pure e) V := by
  intro s t d vis ok
  obtain ⟨rfl,rfl⟩ := pure_ok ok
  exact ⟨.refl _, fun _ => .immediate fun f pre g keep => h f pre g (keep.restrict vis.size)⟩

theorem Rule.map (l : Rule w base P o x a V) (fn : α → β) (gen : Expr → Expr)
    (rule : ∀ f e v, V f e v → W f (gen e) (fn v)) :
    Rule w base P o (do return fn (← x)) (do return gen (← a)) W := by
  intro s t e vis ok
  obtain ⟨d, _, first, result⟩ := bind_ok ok
  obtain ⟨rfl,rfl⟩ := pure_ok result
  obtain ⟨grow, work⟩ := l vis first
  exact ⟨grow, fun env => (work env).map fn (fun _ _ h => rule _ _ _ h)⟩

theorem Rule.binary (l : Rule w base P o x a V) (r : Rule w base P o y b W)
    (fn : α → β → γ) (gen : Expr → Expr → Expr)
    (rule : ∀ f e d v u, V f e v → W f d u → Z f (gen e d) (fn v u)) :
    Rule w base P o (do return fn (← x) (← y)) (do return gen (← a) (← b)) Z := by
  intro s t e vis ok
  obtain ⟨p, m, first, rest⟩ := bind_ok ok
  obtain ⟨q, _, second, result⟩ := bind_ok rest
  obtain ⟨rfl,rfl⟩ := pure_ok result
  obtain ⟨left, ha⟩ := l vis first
  obtain ⟨right, hb⟩ := r (vis.advance left) second
  exact ⟨left.trans right, fun env =>
    (ha (env.left right)).pair (hb (env.right left)) fn (fun _ _ _ l r => rule _ _ _ _ _ l r)⟩

abbrev scalarMeaning (w : World) (k : Cde.Scalar) : ValueRel k.denote :=
  fun f e => ScalarValue w f e k

abbrev Numeric {env : Cde.Dim.Env} {ρ : Cde.Region} {k : Cde.Scalar} (w : World) (base : Nat)
    (P : Assertion) (origin : Context) (st : ρ.denoteIn env)
    (x : (Source env).Exp ρ (.scalar k)) (a : Exp ρ (.scalar k)) :=
  Rule w base P origin (x st) a.run (scalarMeaning w k)

abbrev Boolean {env : Cde.Dim.Env} {ρ : Cde.Region} (w : World) (base : Nat) (P : Assertion)
    (origin : Context) (st : ρ.denoteIn env) (x : (Source env).Exp ρ .bool) (a : Exp ρ .bool) :=
  Rule w base P origin (x st) a.run (Flag w)

abbrev Index {env : Cde.Dim.Env} {ρ : Cde.Region} (w : World) (base : Nat) (P : Assertion)
    (origin : Context) (st : ρ.denoteIn env) (x : (Source env).Exp ρ .index) (a : Exp ρ .index) :=
  Rule w base P origin (x st) a.run (SizeValue w)

end LeanGen.VerifiedCCde.Preservation
