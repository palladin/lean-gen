import LeanGen.VerifiedCCde.Preservation.Rule

/-! The numeric Cde operations, with arbitrary nested operand preludes.
The proofs split on the scalar kind only after the actual builder succeeds. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open LeanGen.Runtime (FloatOp)
variable {w : World} {base : Nat} {P : Assertion} {o : Context} {k d : Cde.Scalar}

theorem Rule.floating {x y : Except Semantics.Fault k.denote} {a b : Build Expr}
    [Cde.IsFloat k] (lp : LP64 w) (op : FloatOp)
    (l : Rule w base P o x a (scalarMeaning w k)) (r : Rule w base P o y b (scalarMeaning w k)) :
    Rule w base P o (do return floatEval k op (← x) (← y))
      (do VerifiedCCde.floating k op (← a) (← b)) (floatValue w k op) := by
  intro s t e vis ok
  obtain ⟨p, m, first, rest⟩ := bind_ok ok
  obtain ⟨q, n, second, result⟩ := bind_ok rest
  obtain ⟨left, ha⟩ := l vis first
  obtain ⟨right, hb⟩ := r (vis.advance left) second
  have shape := result
  rw [floating_eq] at shape
  obtain ⟨_, _, call, ret⟩ := bind_ok shape
  obtain ⟨rfl,rfl⟩ := pure_ok ret
  have last := (Extends.helper call).1
  refine ⟨(left.trans right).trans last, fun env =>
    Evaluation.floatOperands lp (ha (env.left (right.trans last)))
      (hb ((env.right left).left last)) result ?_⟩
  apply (env.right (left.trans right)).helper _ call
  unfold serviceName floatName
  split <;> simp

private theorem cast_shape {s t : Context} {a e : Expr}
    (ok : VerifiedCCde.convert k d a s = .ok (e,t)) :
    Extends s t ∧ (castRuntime k d → Supply w base P s t → Service w base P s "lean_gen_cast") := by
  unfold VerifiedCCde.convert at ok
  split at ok
  · rename_i same
    obtain ⟨rfl,rfl⟩ := pure_ok ok
    exact ⟨.refl _, fun h => (h.1 same).elim⟩
  split at ok
  · rename_i ints
    obtain ⟨rfl,rfl⟩ := pure_ok ok
    exact ⟨.refl _, fun h => (h.2 ints).elim⟩
  obtain ⟨_, _, call, ret⟩ := bind_ok ok
  obtain ⟨rfl,rfl⟩ := pure_ok ret
  exact ⟨(Extends.helper call).1, fun _ supply => supply.helper (.inl rfl) call⟩

variable {env : Cde.Dim.Env} {ρ : Cde.Region} {st : ρ.denoteIn env}
    {x y : (Source env).Exp ρ (.scalar k)} {a b : Exp ρ (.scalar k)}

theorem Numeric.lit (lp : LP64 w) (v : k.denote) :
    Numeric w base P o st ((Source env).lit (k := k) v) (backend.lit v) :=
  Rule.immediate fun _ _ _ _ => ScalarValue.literal lp k v

theorem Numeric.convert (lp : LP64 w) (d : Cde.Scalar) (h : Numeric w base P o st x a) :
    Numeric w base P o st ((Source env).convert k d x) (backend.convert k d a) := by
  intro s t e vis ok
  change (a.run >>= VerifiedCCde.convert k d) s = _ at ok
  obtain ⟨p, m, first, result⟩ := bind_ok ok
  obtain ⟨left, ha⟩ := h vis first
  obtain ⟨right, service⟩ := cast_shape (w := w) (base := base) (P := P) result
  exact ⟨left.trans right, fun res => Evaluation.convert lp (ha (res.left right)) result
    (fun needed => service needed (res.right left))⟩

theorem Numeric.neg (lp : LP64 w) (h : Numeric w base P o st x a) :
    Numeric w base P o st ((Source env).neg x) (backend.neg a) := by
  cases k with
  | int i =>
    exact Rule.map h (Semantics.scalarNum (.int i)).neg
      (fun e => cast (scalar (.int i)) (arith .sub (literal 0) e))
      (fun _ _ _ v => (Integer.neg lp v.integer).scalarValue)
  | f32 | f64 => exact Rule.map h _ _ (fun _ _ _ v => v.negFloat lp)

theorem Numeric.add (lp : LP64 w) (l : Numeric w base P o st x a) (r : Numeric w base P o st y b) :
    Numeric w base P o st ((Source env).add x y) (backend.add a b) := by
  cases k with
  | int i =>
    exact Rule.binary l r (Semantics.scalarNum (.int i)).add
      (fun a b => cast (scalar (.int i)) (arith .add a b))
      (fun _ _ _ _ _ l r => (Integer.add lp l.integer r.integer).scalarValue)
  | f32 | f64 => exact Rule.floating lp .add l r

theorem Numeric.sub (lp : LP64 w) (l : Numeric w base P o st x a) (r : Numeric w base P o st y b) :
    Numeric w base P o st ((Source env).sub x y) (backend.sub a b) := by
  cases k with
  | int i =>
    exact Rule.binary l r (Semantics.scalarNum (.int i)).sub
      (fun a b => cast (scalar (.int i)) (arith .sub a b))
      (fun _ _ _ _ _ l r => (Integer.sub lp l.integer r.integer).scalarValue)
  | f32 | f64 => exact Rule.floating lp .sub l r

theorem Numeric.mul (lp : LP64 w) (l : Numeric w base P o st x a) (r : Numeric w base P o st y b) :
    Numeric w base P o st ((Source env).mul x y) (backend.mul a b) := by
  cases k with
  | int i =>
    exact Rule.binary l r (Semantics.scalarNum (.int i)).mul
      (fun a b => cast (scalar (.int i)) (arith .mul a b))
      (fun _ _ _ _ _ l r => (Integer.mul lp l.integer r.integer).scalarValue)
  | f32 | f64 => exact Rule.floating lp .mul l r

theorem Numeric.div (lp : LP64 w) (l : Numeric w base P o st x a) (r : Numeric w base P o st y b) :
    Numeric w base P o st ((Source env).div x y) (backend.div a b) := by
  cases k with
  | int i =>
    exact Rule.binary l r (Semantics.scalarNum (.int i)).div
      (divide (.int i) false)
      (fun _ _ _ _ _ l r => (Integer.div lp l.integer r.integer).scalarValue)
  | f32 | f64 => exact Rule.floating lp .div l r

theorem Numeric.lt (lp : LP64 w) (l : Numeric w base P o st x a) (r : Numeric w base P o st y b) :
    Boolean w base P o st ((Source env).lt x y) (backend.lt a b) := by
  cases k with
  | int i =>
    exact Rule.binary l r (Semantics.scalarNum (.int i)).lt
      (VerifiedCCde.compare .lt (.int i))
      (fun _ _ _ _ _ l r => Integer.lt lp l.integer r.integer)
  | f32 | f64 => exact Rule.floating lp .lt l r

theorem Numeric.gt (lp : LP64 w) (l : Numeric w base P o st x a) (r : Numeric w base P o st y b) :
    Boolean w base P o st ((Source env).gt x y) (backend.gt a b) := by
  cases k with
  | int i =>
    exact Rule.binary l r (Semantics.scalarNum (.int i)).gt
      (VerifiedCCde.compare .gt (.int i))
      (fun _ _ _ _ _ l r => Integer.gt lp l.integer r.integer)
  | f32 | f64 => exact Rule.floating lp .gt l r

theorem Numeric.equal (lp : LP64 w) (l : Numeric w base P o st x a) (r : Numeric w base P o st y b) :
    Boolean w base P o st ((Source env).equal x y) (backend.equal a b) := by
  cases k with
  | int i =>
    exact Rule.binary l r (Semantics.scalarNum (.int i)).equal
      (VerifiedCCde.compare .eq (.int i))
      (fun _ _ _ _ _ l r => Integer.equal lp l.integer r.integer)
  | f32 | f64 => exact Rule.floating lp .eq l r

theorem Numeric.math [Cde.IsFloat k] (lp : LP64 w) (op : Cde.MathOp)
    (l : Numeric w base P o st x a) (r : Numeric w base P o st y b) :
    Numeric w base P o st ((Source env).math op x y) (backend.math op a b) :=
  Rule.floating lp (.math op) l r

section IntegerOps
variable {i : Cde.IntType} {m n : (Source env).Exp ρ (.scalar (.int i))}
    {p q : Exp ρ (.scalar (.int i))}

theorem Numeric.mod (lp : LP64 w) (l : Numeric w base P o st m p) (r : Numeric w base P o st n q) :
    Numeric w base P o st ((Source env).mod m n) (backend.mod p q) :=
  Rule.binary l r (Semantics.intMod i) (divide (.int i) true)
    (fun _ _ _ _ _ l r => (Integer.mod lp l.integer r.integer).scalarValue)

theorem Numeric.bitwise (lp : LP64 w) (op : Cde.BitOp i)
    (l : Numeric w base P o st m p) (r : Numeric w base P o st n q) :
    Numeric w base P o st ((Source env).bitwise op m n) (backend.bitwise op p q) :=
  Rule.binary l r (Semantics.bitwise op) (bits op)
    (fun _ _ _ _ _ l r => (Integer.bitwise lp op l.integer r.integer).scalarValue)

end IntegerOps

end LeanGen.VerifiedCCde.Preservation
