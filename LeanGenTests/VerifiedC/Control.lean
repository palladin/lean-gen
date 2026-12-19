import LeanGen.VerifiedCCde.Preservation.Kernel

/-! A compiled example with both terminating and infinite C executions.
The infinite case is proved in Lean and never run as a native test. -/

set_option autoImplicit false

namespace LeanGenTests.VerifiedC.Control
open LeanGen LeanGen.VerifiedCCde LeanGen.VerifiedCCde.Preservation

private def body (C : Cde) (x y : C.Exp .empty .i16) : C.Stm .empty .i64 :=
  C.seq (C.while_ (C.lt x y) C.unit) (C.ret (C.cast .i64 (C.sub x y)))

private def second (C : CdeTop.Operations) (x : C.Exp .empty .i16) :
    C.Proc [.base .i16] .i64 :=
  C.argBase "y" fun y => C.procBody (body C x y)

def waitOrSubtract : CdeTop.Kernel [.base .i16, .base .i16] .i64 := .of fun C =>
  C.argBase "x" (second C)

theorem waitOrSubtract_proved : Proved waitOrSubtract := by
  intro w target xs
  let env := Native.dimensions [.base .i16, .base .i16] xs
  let A := Semantics.kernelOperations env
  let B := VerifiedCCde.target.toOperations
  let P := parameters (Native.actuals [.base .i16, .base .i16] xs)
  let x : A.Exp .empty .i16 := fun _ => .ok xs.1
  let a : B.Exp .empty .i16 := paramExpr (scalarAt 0 .i16)
  let y : A.Exp .empty .i16 := fun _ => .ok xs.2
  let b : B.Exp .empty .i16 := paramExpr (scalarAt 1 .i16)
  have left : ScalarExpr (env := env) (ρ := .empty) (k := .i16) w P x a :=
    ScalarExpr.parameter (i := 0) target (fun _ _ h => h.1)
  have right : ScalarExpr (env := env) (ρ := .empty) (k := .i16) w P y b :=
    ScalarExpr.parameter (i := 1) target (fun _ _ h => h.2.1)
  refine ProcedureCode.argBase (hint := "x") (a := second A) (b := second B) ?_
  refine ProcedureCode.argBase (hint := "y") (a := fun z => A.procBody (body A x z))
    (b := fun z => B.procBody (body B a z)) ?_
  refine ProcedureCode.body (a := body A x y) (b := body B a b) ?_
  have test := ScalarExpr.lt target left right
  have value := ScalarExpr.convert target .i64 (ScalarExpr.sub target left right)
  exact Fragment.seq (Fragment.while_ test (Fragment.unit.weaken fun _ _ h => h.1)) (Fragment.ret value)

theorem waitOrSubtract_correct {u : Checked} (h : compileKernel "waitOrSubtract" waitOrSubtract = .ok u) :
    Agrees "waitOrSubtract" waitOrSubtract u :=
  waitOrSubtract_proved.compileKernel h


set_option maxHeartbeats 2600000 in
theorem waitOrSubtract_compiles :
    ∃ u, compileKernel "waitOrSubtract" waitOrSubtract = .ok u ∧
      Agrees "waitOrSubtract" waitOrSubtract u := by
  have success : (compileKernel "waitOrSubtract" waitOrSubtract).isOk = true := by decide +kernel
  cases h : compileKernel "waitOrSubtract" waitOrSubtract with
  | error _ => rw [h] at success; contradiction
  | ok u => exact ⟨u, rfl, waitOrSubtract_correct h⟩

private theorem eval_eq (x y : Int16) :
    Semantics.evalKernel waitOrSubtract (x, y) =
      (do let (_, _) ← Semantics.whileLoop (fun _ : Unit => .ok (decide (x < y)))
            (fun s => .ok ((), s)) ()
          return (x - y).toInt64) := by
  change ((do
    let (_, t) ← Semantics.whileLoop (fun _ : Unit => .ok (decide (x < y)))
      (fun s => .ok ((), s)) ()
    pure ((Cde.Scalar.i16.convert .i64 (x - y)), t)) : Except Semantics.Fault _).map Prod.fst = _
  cases Semantics.whileLoop (fun _ : Unit => .ok (decide (x < y))) (fun s => .ok ((), s)) () <;> rfl

theorem diverges {x y : Int16} (lt : x < y) :
    Semantics.evalKernel waitOrSubtract (x, y) = .error .diverged := by
  rw [eval_eq, Semantics.whileLoop_diverges_of_fixed_state _ _ _ (by simp [lt]) rfl]
  rfl

theorem returns {x y : Int16} (le : y ≤ x) :
    Semantics.evalKernel waitOrSubtract (x, y) = .ok (x - y).toInt64 := by
  rw [eval_eq, Semantics.whileLoop.eq_1]
  simp [Int16.not_lt.mpr le]

end LeanGenTests.VerifiedC.Control
