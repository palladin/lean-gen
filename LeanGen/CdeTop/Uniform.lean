import LeanGen.Cde.Relation
import LeanGen.CdeTop.Link
import LeanGen.CdeTop.KernelModule

/-! A uniform procedure records the same operations on every backend. -/

set_option autoImplicit false

namespace LeanGen.CdeTop.Link

private def SameDescription {α β : Type} (a : Recorded α) (b : Recorded β) : Prop :=
  ∀ s, a.describe s = b.describe s

private def descriptions {A B : Cde} (va : Variables A) (vb : Variables B) :
    Cde.Relation (backend A va) (backend B vb) where
  exp _ _ := SameDescription
  stm _ _ := SameDescription

private theorem app_eq {a b x y : Term} (f : a = b) (h : x = y) : a.app x = b.app y := by
  rw [f, h]

private theorem one (op : Term) {α β : Type} {a : Recorded α} {b : Recorded β}
    (h : SameDescription a b) (s : Scope) : op.app (a.describe s) = op.app (b.describe s) :=
  app_eq rfl (h s)

private theorem two (op : Term) {α β γ δ : Type} {a : Recorded α} {b : Recorded β}
    {x : Recorded γ} {y : Recorded δ} (h : SameDescription a b) (h' : SameDescription x y) (s : Scope) :
    (op.app (a.describe s)).app (x.describe s) = (op.app (b.describe s)).app (y.describe s) :=
  app_eq (one op h s) (h' s)

private theorem three (op : Term) {α β γ δ ε ζ : Type} {a : Recorded α} {b : Recorded β}
    {x : Recorded γ} {y : Recorded δ} {u : Recorded ε} {v : Recorded ζ}
    (h : SameDescription a b) (h' : SameDescription x y) (h'' : SameDescription u v) (s : Scope) :
    ((op.app (a.describe s)).app (x.describe s)).app (u.describe s) =
      ((op.app (b.describe s)).app (y.describe s)).app (v.describe s) :=
  app_eq (two op h h' s) (h'' s)

private theorem initializer_array {E : Cde.Ty → Type} {t : Cde.Ty} {n : Nat}
    (a : Fin (n+1) → Cde.Initializer (fun u => Recorded (E u)) t) (s : Scope) :
    (initializer (.array a)).describe s =
      (Vector.ofFn fun i => (initializer (a i)).describe s).foldl Term.app (.op "array") := by
  let items := Vector.ofFn fun i => initializer (a i)
  have mapped : items.map (fun x => x.describe s) = Vector.ofFn (fun i => (initializer (a i)).describe s) :=
    Vector.map_ofFn
  rw [← mapped, Vector.foldl_map]
  rfl

private theorem initializer_congr {A B : Cde} {va : Variables A} {vb : Variables B} {σ : Cde.Region}
    {t : Cde.Ty} {a b} (h : Cde.Relation.Initializers (descriptions va vb) σ (t := t) a b) :
    SameDescription (initializer a) (initializer b) := by
  induction h with
  | value hx => exact one _ hx
  | last _ ih => exact one _ ih
  | cons _ _ ih jh => exact two _ ih jh
  | array h ih =>
    intro s
    rw [initializer_array, initializer_array]
    have same := funext (fun i => ih i s)
    rw [same]

-- Most object operations just append their operand descriptions to a fixed operation tag.
local macro "recorded_op" : tactic =>
  `(tactic| (
    repeat' intro _
    first
      | rfl
      | (apply one <;> assumption)
      | (apply two <;> assumption)
      | (apply three <;> assumption)))

private theorem descriptions_laws {A B : Cde} (va : Variables A) (vb : Variables B) :
    (descriptions va vb).Laws where
  num := by intro σ k; constructor <;> recorded_op
  sizeOps := by intro σ; constructor <;> recorded_op
  convert := by recorded_op
  modConst := by recorded_op
  logAnd := by recorded_op
  and := by recorded_op
  or := by recorded_op
  cond := by recorded_op
  check := by recorded_op
  dim := by recorded_op
  fin := by recorded_op
  checkFin := by recorded_op
  forFin := by
    intro σ n a b h s
    exact app_eq rfl (h (fun _ => rfl) s.next)
  arrayGet' := by recorded_op
  arraySet := by recorded_op
  borrow := by recorded_op
  load := by recorded_op
  store := by recorded_op
  fieldAddr := by recorded_op
  elementAddr := by recorded_op
  unit := by recorded_op
  seq := by recorded_op
  if_ := by recorded_op
  letL := by
    intro σ t u hv a b h f g j s
    exact app_eq (one _ h s) (j (fun _ => rfl) s.next)
  newRef := by
    intro σ t u hv lt lu
    dsimp only
    intro a b h f g j s
    exact app_eq (one _ h s) (j (fun _ => rfl) s.next)
  newStorage := by
    intro σ t u base lt lu
    dsimp only
    intro a b h f g j s
    exact app_eq (one _ (initializer_congr h) s) (j (fun _ => rfl) s.next)
  weaken := by recorded_op
  for_ := by
    intro σ a b h x y j f g l s
    exact app_eq (two _ h j s) (l (fun _ => rfl) s.next)
  while_ := by recorded_op
  ret := by recorded_op

private def procedureDescriptions {A B : CdeTop} (va : Variables A.toCde) (vb : Variables B.toCde)
    (ia : Bind A) (ib : Bind B) : Relation (top A va @ia) (top B vb @ib) where
  toRelation := descriptions va vb
  proc _ _ := SameDescription
  symbol _ _ a b := a.definition = b.definition
  mod _ _ _ := True

private theorem call_congr {A B : CdeTop} {va : Variables A.toCde} {vb : Variables B.toCde}
    {ia : Bind A} {ib : Bind B} {σ : Cde.Region} {r : Cde.Scalar} (ps : List Param)
    {a : Recorded (Call (A.Exp σ) r ps)} {b : Recorded (Call (B.Exp σ) r ps)}
    (h : SameDescription a b) :
    (procedureDescriptions va vb @ia @ib).operations.calls σ r ps (call ps a) (call ps b) := by
  induction ps with
  | nil => exact h
  | cons p rest ih =>
    cases p with
    | base k =>
      intro x y j
      exact ih (fun s => app_eq (h s) (j s))
    | array k =>
      intro n x y j
      exact ih (fun s => app_eq (app_eq (h s) rfl) (j s))

private theorem procedureDescriptions_laws {A B : CdeTop}
    (va : Variables A.toCde) (vb : Variables B.toCde) (ia : Bind A) (ib : Bind B) :
    (procedureDescriptions va vb @ia @ib).Laws where
  toLaws := descriptions_laws va vb
  procBody := by intro r a b h s; exact one _ h s
  argBase := by
    intro k r ps hint a b h s
    exact app_eq rfl (h (fun _ => rfl) s.next)
  argArray := by
    intro k r ps hint a b h s
    exact app_eq rfl (h (.param s.arrays) (fun _ => rfl) ⟨s.level + 1, s.arrays + 1⟩)
  call := by
    intro σ ps r a b h
    apply call_congr
    change a.definition = b.definition at h
    intro s
    change Term.reference _ _ _ _ = Term.reference _ _ _ _
    rw [h]
  define := by intro _ _ _ _ _ _; trivial
  pure := by intro _ _ _ _ _ _; trivial
  bind := by intro _ _ _ _ _ _ _ _ _ _ _ _; trivial

/-- Every uniform final procedure records the same body, at any binder depth, even when
the two underlying interpreters use different representations and linkers. -/
theorem uniform_same_description {ps : List Param} {r : Cde.Scalar}
    {p : (C : CdeTop) → C.Proc ps r} (uniform : Uniform p) {A B : CdeTop}
    (va : Variables A.toCde) (vb : Variables B.toCde) (ia : Bind A) (ib : Bind B) (scope : Scope) :
    (p (top A va @ia)).describe scope = (p (top B vb @ib)).describe scope :=
  uniform _ _ (procedureDescriptions va vb @ia @ib) (procedureDescriptions_laws va vb @ia @ib) scope

theorem open_same_description {scope : List Prototype} {ps : List Param} {r : Cde.Scalar}
    (p : OpenKernel scope ps r) {A B : CdeTop} {va : Variables A.toCde} {vb : Variables B.toCde}
    {ia : Bind A} {ib : Bind B} (a : Symbols (Symbol A.Symbol) scope) (b : Symbols (Symbol B.Symbol) scope)
    (same : ∀ {q} (i : Declared scope q), (a i).definition = (b i).definition) (s : Scope) :
    (p.build (top A va @ia) a).describe s =
      (p.build (top B vb @ib) b).describe s := by
  let R := (procedureDescriptions va vb @ia @ib).operations
  have d := p.construction _ _ R @a @b (fun i => same i)
  exact d.preserves (procedureDescriptions_laws va vb @ia @ib).operations s

end LeanGen.CdeTop.Link
