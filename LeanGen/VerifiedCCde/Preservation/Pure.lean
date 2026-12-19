import LeanGen.VerifiedCCde.Preservation.Floating

/-! Composition in the two real Cde interpretations when an expression requires
no prelude. The relation concerns the current C store, so bound values can also
be parameters, temporaries, loop indices, or loads from initialized locals. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast
open Cde (Region Ty)

abbrev Source (env : Cde.Dim.Env) := Semantics.backendWith env
abbrev ValueRel (α : Type) := Store → Expr → α → Prop

def PureValue {σ α : Type} (P : Invariant σ) (V : ValueRel α)
    (x : σ → Except Semantics.Fault α) (a : Build Expr) : Prop :=
  ∀ c, ∃ e, a c = .ok (e, c) ∧ ∀ s f, P s f → ∃ v, x s = .ok v ∧ V f e v

variable {σ α β γ : Type} {P : Invariant σ}
    {X : ValueRel α} {Y : ValueRel β} {Z : ValueRel γ}
    {x : σ → Except Semantics.Fault α} {y : σ → Except Semantics.Fault β}
    {a b : Build Expr}

theorem PureValue.mono {R : Invariant σ} (h : PureValue P X x a)
    (pre : ∀ s f, R s f → P s f) : PureValue R X x a := by
  intro c
  obtain ⟨e, run, val⟩ := h c
  exact ⟨e, run, fun s f hr => val s f (pre s f hr)⟩

theorem PureValue.map (h : PureValue P X x a) (fn : α → β) (gen : Expr → Expr)
    (rule : ∀ f e v, X f e v → Y f (gen e) (fn v)) :
    PureValue P Y (fun s => do return fn (← x s)) (do return gen (← a)) := by
  intro c
  obtain ⟨e, run, val⟩ := h c
  refine ⟨gen e, ?_, ?_⟩
  · simp only [bind, StateT.bind, run, Except.bind]; rfl
  · intro s f pre
    obtain ⟨v, ok, hv⟩ := val s f pre
    exact ⟨_, by simp only [ok, Semantics.bind_ok, Semantics.pure_eq_ok], rule f e v hv⟩

theorem PureValue.binary (l : PureValue P X x a) (r : PureValue P Y y b)
    (fn : α → β → γ) (gen : Expr → Expr → Expr)
    (rule : ∀ f e d v u, X f e v → Y f d u → Z f (gen e d) (fn v u)) :
    PureValue P Z (fun s => do return fn (← x s) (← y s)) (do return gen (← a) (← b)) := by
  intro c
  obtain ⟨e, he, left⟩ := l c
  obtain ⟨d, hd, right⟩ := r c
  refine ⟨gen e d, ?_, ?_⟩
  · simp only [bind, StateT.bind, he, hd, Except.bind]; rfl
  · intro s f pre
    obtain ⟨v, hv, pv⟩ := left s f pre
    obtain ⟨u, hu, pu⟩ := right s f pre
    refine ⟨_, ?_, rule f e d v u pv pu⟩
    simp only [hv, hu, Semantics.bind_ok, Semantics.pure_eq_ok]

abbrev ScalarExpr {env : Cde.Dim.Env} {ρ : Region} {k : Cde.Scalar}
    (w : World) (P : Invariant (ρ.denoteIn env))
    (x : (Source env).Exp ρ (.scalar k)) (a : Exp ρ (.scalar k)) :=
  PureValue P (fun f e => ScalarValue w f e k) x a.run

abbrev TestExpr {env : Cde.Dim.Env} {ρ : Region}
    (w : World) (P : Invariant (ρ.denoteIn env))
    (x : (Source env).Exp ρ .bool) (a : Exp ρ .bool) :=
  PureValue P (Flag w) x a.run

section Scalar
variable {env : Cde.Dim.Env} {ρ : Region} {w : World} {P : Invariant (ρ.denoteIn env)}
  {k : Cde.Scalar} {x : (Source env).Exp ρ (.scalar k)} {a : Exp ρ (.scalar k)}

theorem ScalarExpr.lit (target : LP64 w) (v : k.denote) :
    ScalarExpr w P ((Source env).lit (k := k) v) (backend.lit v) := by
  intro c
  refine ⟨cast (scalar k) (literal (k.toBits v)), rfl, ?_⟩
  exact fun _ _ _ => ⟨v, rfl, ScalarValue.literal target k v⟩

theorem ScalarExpr.neg (target : LP64 w) (h : ScalarExpr w P x a) :
    ScalarExpr w P ((Source env).neg x) (backend.neg a) := by
  cases k with
  | int i =>
    exact PureValue.map h (Semantics.scalarNum (.int i)).neg
      (fun e => cast (scalar (.int i)) (arith .sub (literal 0) e))
      (fun _ _ _ v => Integer.scalarValue (Integer.neg target v.integer))
  | f32 | f64 =>
    exact PureValue.map h _ _ (fun _ _ _ v => v.negFloat target)

end Scalar

section Integers
variable {env : Cde.Dim.Env} {ρ : Region} {w : World} {P : Invariant (ρ.denoteIn env)}
  {i : Cde.IntType} {x y : (Source env).Exp ρ (.scalar (.int i))} {a b : Exp ρ (.scalar (.int i))}

theorem ScalarExpr.add (target : LP64 w) (l : ScalarExpr w P x a) (r : ScalarExpr w P y b) :
    ScalarExpr w P ((Source env).add x y) (backend.add a b) := by
  exact PureValue.binary l r (Semantics.scalarNum (.int i)).add
    (fun e d => cast (scalar (.int i)) (arith .add e d))
    (fun _ _ _ _ _ v u => Integer.scalarValue (Integer.add target v.integer u.integer))

theorem ScalarExpr.sub (target : LP64 w) (l : ScalarExpr w P x a) (r : ScalarExpr w P y b) :
    ScalarExpr w P ((Source env).sub x y) (backend.sub a b) := by
  exact PureValue.binary l r (Semantics.scalarNum (.int i)).sub
    (fun e d => cast (scalar (.int i)) (arith .sub e d))
    (fun _ _ _ _ _ v u => Integer.scalarValue (Integer.sub target v.integer u.integer))

theorem ScalarExpr.mul (target : LP64 w) (l : ScalarExpr w P x a) (r : ScalarExpr w P y b) :
    ScalarExpr w P ((Source env).mul x y) (backend.mul a b) := by
  exact PureValue.binary l r (Semantics.scalarNum (.int i)).mul
    (fun e d => cast (scalar (.int i)) (arith .mul e d))
    (fun _ _ _ _ _ v u => Integer.scalarValue (Integer.mul target v.integer u.integer))

theorem ScalarExpr.lt (target : LP64 w) (l : ScalarExpr w P x a) (r : ScalarExpr w P y b) :
    TestExpr w P ((Source env).lt x y) (backend.lt a b) := by
  exact PureValue.binary l r (Semantics.scalarNum (.int i)).lt
    (VerifiedCCde.compare .lt (.int i))
    (fun _ _ _ _ _ v u => Integer.lt target v.integer u.integer)

theorem ScalarExpr.gt (target : LP64 w) (l : ScalarExpr w P x a) (r : ScalarExpr w P y b) :
    TestExpr w P ((Source env).gt x y) (backend.gt a b) := by
  exact PureValue.binary l r (Semantics.scalarNum (.int i)).gt
    (VerifiedCCde.compare .gt (.int i))
    (fun _ _ _ _ _ v u => Integer.gt target v.integer u.integer)

theorem ScalarExpr.equal (target : LP64 w) (l : ScalarExpr w P x a) (r : ScalarExpr w P y b) :
    TestExpr w P ((Source env).equal x y) (backend.equal a b) := by
  exact PureValue.binary l r (Semantics.scalarNum (.int i)).equal
    (VerifiedCCde.compare .eq (.int i))
    (fun _ _ _ _ _ v u => Integer.equal target v.integer u.integer)

theorem ScalarExpr.bitwise (target : LP64 w) (op : Cde.BitOp i)
    (l : ScalarExpr w P x a) (r : ScalarExpr w P y b) :
    ScalarExpr w P ((Source env).bitwise op x y) (backend.bitwise op a b) :=
  PureValue.binary l r (Semantics.bitwise op) (bits op)
    (fun _ _ _ _ _ v u => Integer.scalarValue (Integer.bitwise target op v.integer u.integer))

theorem ScalarExpr.convert (target : LP64 w) (j : Cde.IntType) (l : ScalarExpr w P x a) :
    ScalarExpr w P ((Source env).convert (.int i) (.int j) x)
      (backend.convert (.int i) (.int j) a) := by
  intro c
  obtain ⟨e, he, eval⟩ := l c
  have lowered : ∃ d, VerifiedCCde.convert (.int i) (.int j) e c = .ok (d, c) := by
    unfold VerifiedCCde.convert
    split <;> exact ⟨_, rfl⟩
  obtain ⟨d, hd⟩ := lowered
  refine ⟨d, ?_, ?_⟩
  · change (a.run c >>= fun p => VerifiedCCde.convert (.int i) (.int j) p.1 p.2) = _
    rw [he]; exact hd
  · intro s f pre
    obtain ⟨v, eq, val⟩ := eval s f pre
    obtain ⟨d', eq', out⟩ := Integer.convert target j val.integer c
    rw [hd] at eq'
    cases eq'
    refine ⟨_, ?_, Integer.scalarValue out⟩
    change (do return (Cde.Scalar.int i).convert (.int j) (← x s)) = _
    rw [eq]; rfl

end Integers
end LeanGen.VerifiedCCde.Preservation
