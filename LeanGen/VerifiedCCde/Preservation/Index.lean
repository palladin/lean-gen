import LeanGen.VerifiedCCde.Preservation.Numeric

/-! Dimension resolution and the natural-number operations of the final
interface, including checked arithmetic and finite array indices. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

variable {w : World} {base : Nat} {P : Assertion} {o s t : Context}
    {env : Cde.Dim.Env} {ρ : Cde.Region} {st : ρ.denoteIn env}
    {x y lim : (Source env).Exp ρ .index} {a b c : Exp ρ .index} {e : Expr}

def Dimensions (w : World) (base : Nat) (P : Assertion) (o : Context) (env : Cde.Dim.Env) : Prop :=
  ∀ i expr, o.dimensions[i]? = some expr →
    ∀ f, P f → Durable base o (sizesAt w expr) f (env i)

theorem fixed_ok {n : Nat} (ok : dimension (.fixed n) s = .ok (e,t)) :
    n < 2 ^ 64 ∧ e = literal n ∧ s = t := by
  by_cases lt : n < 2 ^ 64
  · simp only [dimension, lt, ↓reduceIte] at ok
    obtain ⟨rfl,rfl⟩ := pure_ok ok
    exact ⟨lt,rfl,rfl⟩
  · simp only [dimension, lt, ↓reduceIte] at ok
    contradiction

theorem dimension_ok {n : Cde.Dim} (dims : Dimensions w base P o env) (vis : Visible o s)
    (ok : dimension n s = .ok (e,t)) :
    s = t ∧ ∀ f, P f → Durable base s (sizesAt w e) f (n.eval env) := by
  cases n with
  | fixed n =>
    obtain ⟨lt,rfl,rfl⟩ := fixed_ok ok
    exact ⟨rfl, fun _ _ _ _ => .literal lt⟩
  | param i =>
    have get_s : (get : Build Context) s = .ok (s,s) := rfl
    simp only [dimension, StateT.bind, bind, get_s, Except.bind, vis.dimensions] at ok
    cases hx : o.dimensions[i]? with
    | none => rw [hx] at ok; contradiction
    | some v =>
      rw [hx] at ok
      cases ok
      exact ⟨rfl, fun f pre _ keep => dims i _ hx f pre _ (keep.restrict vis.size)⟩

theorem Index.dim (dims : Dimensions w base P o env) (n : Cde.Dim) :
    Index w base P o st ((Source env).dim n) (backend.dim n) := by
  intro s t e vis ok
  obtain ⟨rfl, val⟩ := dimension_ok (n := n) dims vis ok
  exact ⟨.refl _, fun _ => .immediate val⟩

abbrev FiniteIndex {env : Cde.Dim.Env} {ρ : Cde.Region} {n : Cde.Dim}
    (w : World) (base : Nat) (P : Assertion) (origin : Context) (st : ρ.denoteIn env)
    (x : (Source env).Exp ρ (.fin n)) (a : Exp ρ (.fin n)) :=
  Rule w base P origin (x st) a.run (fun f e i => SizeValue w f e i.val)

theorem FiniteIndex.fin {n : Nat} (i : Fin n) :
    FiniteIndex w base P o st ((Source env).fin i) (backend.fin i) := by
  intro s t e vis ok
  obtain ⟨lt,rfl,rfl⟩ := fixed_ok (n := i.val) ok
  exact ⟨.refl _, fun _ => .immediate fun _ _ _ _ => .literal lt⟩

theorem Index.checkFin (dims : Dimensions w base P o env) (n : Cde.Dim)
    (h : Index w base P o st x a) :
    FiniteIndex w base P o st ((Source env).checkFin n x) (backend.checkFin n a) := by
  intro s t e vis ok
  change (do let i ← a.run; ensure (cmp .lt i (← dimension n)); pure i : Build Expr) s = _ at ok
  obtain ⟨i, m, first, rest⟩ := bind_ok ok
  obtain ⟨bound, _, dim, rest⟩ := bind_ok rest
  obtain ⟨_, _, check, result⟩ := bind_ok rest
  obtain ⟨rfl, rfl⟩ := pure_ok result
  obtain ⟨before, val⟩ := h vis first
  obtain ⟨rfl, limit⟩ := dimension_ok dims (vis.advance before) dim
  obtain ⟨after, abort⟩ := Extends.ensure check
  exact ⟨before.trans after, fun res => (val (res.left after)).checkFin check
    (res.abort abort) (fun f pre => (limit f pre).now)⟩

theorem Index.ofByte {i : (Source env).Exp ρ .u8} {p : Exp ρ .u8} (lp : LP64 w)
    (h : Numeric w base P o st i p) :
    Index w base P o st ((Source env).sizeOps.ofByte i) (backend.sizeOps.ofByte p) :=
  Rule.map h UInt8.toNat (cast word) (fun _ _ _ v => SizeValue.ofByte lp v.integer)

theorem Index.toUInt64 (h : Index w base P o st x a) :
    Numeric w base P o st ((Source env).sizeOps.toUInt64 x) (backend.sizeOps.toUInt64 a) := by
  intro s t e vis ok
  obtain ⟨grow, run⟩ := h vis ok
  exact ⟨grow, fun res => (run res).map Nat.toUInt64 (fun _ _ val => val.integer.scalarValue)⟩

theorem Index.div (lp : LP64 w) (l : Index w base P o st x a) (r : Index w base P o st y b) :
    Index w base P o st ((Source env).sizeOps.div x y) (backend.sizeOps.div a b) :=
  Rule.binary l r (· / ·) (divide .u64 false) (fun _ _ _ _ _ l r => l.div lp r)

theorem Index.mod (lp : LP64 w) (l : Index w base P o st x a) (r : Index w base P o st y b) :
    Index w base P o st ((Source env).sizeOps.mod x y) (backend.sizeOps.mod a b) :=
  Rule.binary l r (· % ·) (divide .u64 true) (fun _ _ _ _ _ l r => l.mod lp r)

theorem Index.lt (l : Index w base P o st x a) (r : Index w base P o st y b) :
    Boolean w base P o st ((Source env).sizeOps.lt x y) (backend.sizeOps.lt a b) :=
  Rule.binary l r (fun x y => decide (x < y)) (cmp .lt) (fun _ _ _ _ _ l r => l.less r)

theorem Index.equal (l : Index w base P o st x a) (r : Index w base P o st y b) :
    Boolean w base P o st ((Source env).sizeOps.equal x y) (backend.sizeOps.equal a b) :=
  Rule.binary l r (· == ·) (cmp .eq) (fun _ _ _ _ _ l r => l.equal r)

theorem Index.distance (l : Index w base P o st x a) (r : Index w base P o st y b) :
    Index w base P o st ((Source env).sizeOps.distance x y) (backend.sizeOps.distance a b) := by
  intro s t e vis ok
  change (do let i ← a.run; let j ← b.run; ensure (cmp .le i j)
             pure (arith .sub j i) : Build Expr) s = _ at ok
  obtain ⟨p, m, first, rest⟩ := bind_ok ok
  obtain ⟨q, n, second, rest⟩ := bind_ok rest
  obtain ⟨_, _, check, result⟩ := bind_ok rest
  obtain ⟨rfl,rfl⟩ := pure_ok result
  obtain ⟨left, ha⟩ := l vis first
  obtain ⟨right, hb⟩ := r (vis.advance left) second
  obtain ⟨last, abort⟩ := Extends.ensure check
  exact ⟨(left.trans right).trans last, fun res =>
    (ha (res.left (right.trans last))).distance (hb ((res.right left).left last)) check (res.abort abort)⟩

private theorem bounded_shape {mul : Bool} {p q r : Expr} {policy : Cde.SizeOverflow}
    (ok : bounded mul p q r policy s = .ok (e,t)) :
    Extends s t ∧ (policy = .reject → Uses t "abort") := by
  cases policy with
  | clamp =>
    obtain ⟨_, rfl⟩ := pure_ok ok
    exact ⟨.refl _, fun h => by contradiction⟩
  | reject =>
    unfold bounded at ok
    obtain ⟨_, _, check, result⟩ := bind_ok ok
    obtain ⟨_, rfl⟩ := pure_ok result
    exact ⟨(Extends.ensure check).1, fun _ => (Extends.ensure check).2⟩

theorem Index.bounded (mul : Bool) (policy : Cde.SizeOverflow)
    (l : Index w base P o st x a) (r : Index w base P o st y b) (m : Index w base P o st lim c) :
    Rule w base P o (do limitSize policy (requested mul (← x st) (← y st)) (← lim st))
      (do VerifiedCCde.bounded mul (← a.run) (← b.run) (← c.run) policy) (SizeValue w) := by
  intro s t e vis ok
  obtain ⟨p, i, first, rest⟩ := bind_ok ok
  obtain ⟨q, j, second, rest⟩ := bind_ok rest
  obtain ⟨d, k, third, result⟩ := bind_ok rest
  obtain ⟨left, ha⟩ := l vis first
  obtain ⟨right, hb⟩ := r (vis.advance left) second
  obtain ⟨bound, hc⟩ := m ((vis.advance left).advance right) third
  obtain ⟨last, use⟩ := bounded_shape result
  have middle := left.trans right
  refine ⟨(middle.trans bound).trans last, fun res => ?_⟩
  exact Evaluation.bounded (ha (res.left (right.trans (bound.trans last))))
    (hb ((res.right left).left (bound.trans last))) (hc ((res.right middle).left last)) result
    (fun p => res.abort (use p))

theorem Index.add (policy : Cde.SizeOverflow)
    (l : Index w base P o st x a) (r : Index w base P o st y b) (m : Index w base P o st lim c) :
    Index w base P o st ((Source env).sizeOps.add x y lim policy) (backend.sizeOps.add a b c policy) := by
  cases policy <;> exact Index.bounded false _ l r m

theorem Index.mul (policy : Cde.SizeOverflow)
    (l : Index w base P o st x a) (r : Index w base P o st y b) (m : Index w base P o st lim c) :
    Index w base P o st ((Source env).sizeOps.mul x y lim policy) (backend.sizeOps.mul a b c policy) := by
  cases policy <;> exact Index.bounded true _ l r m

end LeanGen.VerifiedCCde.Preservation
