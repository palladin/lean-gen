import LeanGen.VerifiedCCde.Preservation.Helper

/-! Execute the generated C statements for scalar conversions, floating-point
arithmetic, comparisons and math functions. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open LeanGen.Runtime (FloatOp)

variable {α : Type} {base : Nat} {w : World} {P : Assertion} {s t : Context}
    {a b e : Expr} {k d : Cde.Scalar} {x y : k.denote} {op : FloatOp}

def floatName (k : Cde.Scalar) :=
  if k.width == 32 then "lean_gen_f32" else "lean_gen_f64"

theorem scalarTag_fits (k : Cde.Scalar) : Runtime.scalarTag k < 2 ^ 64 := by
  cases k with
  | int i => cases i <;> decide
  | _ => decide

theorem floatTag_fits (op : FloatOp) : op.tag < 2 ^ 64 := by
  cases op with
  | math f => cases f <;> decide
  | _ => decide

theorem Evaluation.castCall (lp : LP64 w) (service : Service w base P s "lean_gen_cast")
    (arg : ∀ f, P f → ScalarValue w f a k x)
    (ok : (do
      let z ← VerifiedCCde.helper "lean_gen_cast" (literal (Runtime.scalarTag k)) (literal (Runtime.scalarTag d)) a
      pure (cast (scalar d) z) : Build Expr) s = .ok (e,t)) :
    Evaluation w base P s t (.ok (k.convert d x)) (fun g => ScalarValue w g e d) := by
  obtain ⟨z, _, call, ret⟩ := bind_ok ok
  obtain ⟨rfl, rfl⟩ := pure_ok ret
  refine Evaluation.helper (V := fun g v => ScalarValue w g (cast (scalar d) v) d) call service ?_
  intro f pre
  obtain ⟨i, word, hi⟩ := (arg f pre).argument lp
  obtain ⟨r, select, eq⟩ := cast_response k d i
  rw [hi] at eq
  exact ⟨(Runtime.scalarTag k).toUInt64, (Runtime.scalarTag d).toUInt64, i, r, RuntimeArgs.triple (Word.literal (scalarTag_fits k))
    (Word.literal (scalarTag_fits d)) word, select, fun _ h => Word.result lp h eq⟩

def floatResult (k : Cde.Scalar) (op : FloatOp) (z : Expr) :=
  match op with
  | .lt | .gt | .eq => cast flag z
  | _ => cast (scalar k) z

theorem floating_eq :
    floating k op a b = (do
      let z ← helper (floatName k) (literal op.tag) a b
      pure (floatResult k op z)) := by
  cases op <;> rfl

theorem Evaluation.floatCall [Cde.IsFloat k] {eval : k.denote → k.denote → α} {V : ValueRel α}
    (lp : LP64 w) (service : Service w base P s (floatName k))
    (args : ∀ f, P f → ScalarValue w f a k x ∧ ScalarValue w f b k y)
    (ok : floating k op a b s = .ok (e,t))
    (post : ∀ (i j r : UInt64) f v, op.matches k i j r → Word w f v r.toBitVec →
      V f (floatResult k op v) (eval (Runtime.decode k i) (Runtime.decode k j))) :
    Evaluation w base P s t (.ok (eval x y)) (fun g => V g e) := by
  rw [floating_eq] at ok
  obtain ⟨z, _, call, ret⟩ := bind_ok ok
  obtain ⟨rfl, rfl⟩ := pure_ok ret
  refine Evaluation.helper (V := fun g v => V g (floatResult k op v)) call service ?_
  intro f pre
  obtain ⟨l, r⟩ := args f pre
  obtain ⟨i, left, hi⟩ := l.argument lp
  obtain ⟨j, right, hj⟩ := r.argument lp
  obtain ⟨v, select, eq⟩ := float_response k op i j
  refine ⟨op.tag.toUInt64, i, j, v, RuntimeArgs.triple (Word.literal (floatTag_fits op)) left right,
    select, fun g h => ?_⟩
  rw [← hi, ← hj]
  exact post i j v g z eq h

def FloatOutput (k : Cde.Scalar) : FloatOp → Type
  | .lt | .gt | .eq => Bool
  | _ => k.denote

def floatValue (w : World) (k : Cde.Scalar) : (op : FloatOp) → ValueRel (FloatOutput k op)
  | .lt | .gt | .eq => Flag w
  | .add | .sub | .mul | .div | .math _ => fun f z => ScalarValue w f z k

def floatEval (k : Cde.Scalar) [Cde.IsFloat k] :
    (op : FloatOp) → k.denote → k.denote → FloatOutput k op
  | .add => (Semantics.scalarNum k).add
  | .sub => (Semantics.scalarNum k).sub
  | .mul => (Semantics.scalarNum k).mul
  | .div => (Semantics.scalarNum k).div
  | .eq => (Semantics.scalarNum k).equal
  | .lt => (Semantics.scalarNum k).lt
  | .gt => (Semantics.scalarNum k).gt
  | .math fn => fn.eval k

theorem Evaluation.floating [fl : Cde.IsFloat k] (lp : LP64 w) (service : Service w base P s (floatName k))
    (args : ∀ f, P f → ScalarValue w f a k x ∧ ScalarValue w f b k y)
    (ok : VerifiedCCde.floating k op a b s = .ok (e,t)) :
    Evaluation w base P s t (.ok (floatEval k op x y))
      (fun g => floatValue w k op g e) := by
  refine floatCall (eval := floatEval k op) (V := floatValue w k op) lp service args ok ?_
  intro i j r f v eq output
  cases op with
  | add | sub | mul | div => exact Word.result lp output eq
  | eq | lt | gt => exact Word.flag lp output eq
  | math fn => cases fl <;> exact Word.result lp output eq

abbrev scalarAtExpr (w : World) (k : Cde.Scalar) (a : Expr) : Meaning k.denote :=
  fun f => ScalarValue w f a k

variable {u v : Context} {l r : Except Semantics.Fault k.denote}

theorem Evaluation.floatOperands [fl : Cde.IsFloat k] (lp : LP64 w)
    (left : Evaluation w base P s t l (scalarAtExpr w k a))
    (right : Evaluation w base P t u r (scalarAtExpr w k b))
    (ok : VerifiedCCde.floating k op a b u = .ok (e,v))
    (service : Service w base P u (floatName k)) :
    Evaluation w base P s v (do return floatEval k op (← l) (← r))
      (fun g => floatValue w k op g e) := by
  refine left.pairWith (fn := fun x y => .ok (floatEval k op x y)) right (k.ofBits 0, k.ofBits 0) ?_
  intro x y
  refine Evaluation.floating (x := x) (y := y) lp ?_ (fun _ h => h.2.now) ok
  exact service.preserve (fun _ _ h keep => h.advance keep (Nat.le_refl _))

def castRuntime (src dst : Cde.Scalar) :=
  ¬(src == dst) = true ∧ ¬(src.intType?.isSome && dst.intType?.isSome) = true

private theorem intCast {i j : Cde.IntType} {l : Except Semantics.Fault i.denote}
    (lp : LP64 w) (h : Evaluation w base P s t l (scalarAtExpr w (.int i) a))
    (ok : VerifiedCCde.convert (.int i) (.int j) a t = .ok (e,u)) :
    Evaluation w base P s u (do return (Cde.Scalar.int i).convert (.int j) (← l))
      (scalarAtExpr w (.int j) e) := by
  have eq : t = u := by
    unfold VerifiedCCde.convert at ok
    split at ok <;> exact (pure_ok ok).2
  subst u
  refine h.map _ ?_
  intro f x val
  obtain ⟨_, computed, cv⟩ := Integer.convert lp j val.integer t
  rw [ok] at computed
  cases computed
  exact cv.scalarValue

theorem Evaluation.convert (lp : LP64 w) (h : Evaluation w base P s t l (scalarAtExpr w k a))
    (ok : VerifiedCCde.convert k d a t = .ok (e,u))
    (service : castRuntime k d → Service w base P t "lean_gen_cast") :
    Evaluation w base P s u (do return k.convert d (← l)) (scalarAtExpr w d e) := by
  by_cases same : (k == d) = true
  · have eq : k = d := by
      cases k <;> cases d <;> try rfl
      all_goals try contradiction
      rename_i i j
      cases i <;> cases j <;> first | rfl | contradiction
    subst d
    unfold VerifiedCCde.convert at ok
    simp only [same, ↓reduceIte] at ok
    obtain ⟨rfl, rfl⟩ := pure_ok ok
    exact h.map _ (by intro f x val; rw [Native.conversion_self]; exact val)
  by_cases ints : (k.intType?.isSome && d.intType?.isSome) = true
  · cases k <;> cases d <;> first | contradiction | exact intCast lp h ok
  unfold VerifiedCCde.convert at ok
  simp only [same, ints, Bool.false_eq_true, ↓reduceIte] at ok
  refine h.chain (k.ofBits 0) ?_
  intro x
  refine Evaluation.castCall (x := x) lp ?_ (fun _ pre => pre.2.now) ok
  exact (service ⟨same, ints⟩).preserve (fun _ _ h keep => h.advance keep (Nat.le_refl _))

end LeanGen.VerifiedCCde.Preservation
