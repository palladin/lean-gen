import LeanGen.CdeTop

/-! Procedure argument order and dimension slots shared by the final interpreters. -/

set_option autoImplicit false

namespace LeanGen.Native
open CdeTop (Param ProcArgs)

/-- Scalar values consume one argument word, buffers consume two. -/
inductive Actual where
  | scalar (k : Cde.Scalar) (x : k.denote)
  | array (k : Cde.Scalar) (xs : Array k.denote)

def actuals : (ps : List Param) → ProcArgs ps → List Actual
  | [], _ => []
  | .base k :: ps, xs =>
    let pair := ProcArgs.uncons (.base k) ps xs
    .scalar k pair.1 :: actuals ps pair.2
  | .array k :: ps, xs =>
    let pair := ProcArgs.uncons (.array k) ps xs
    .array k pair.1 :: actuals ps pair.2

/-- Array lengths populate the dimension environment in parameter order. -/
abbrev dimensions (ps : List Param) (xs : ProcArgs ps) : Cde.Dim.Env :=
  fun i => (ProcArgs.sizes ps xs)[i]?.getD 0

/-- Later parameters preserve the dimension slots already assigned. -/
theorem sizes_preserved {i n : Nat} (ps : List Param) (xs : ProcArgs ps)
    (initial : Array Nat) (h : initial[i]? = some n) :
    (ProcArgs.sizes ps xs initial)[i]? = some n := by
  induction ps generalizing initial with
  | nil => exact h
  | cons p ps ih =>
    rw [ProcArgs.sizes, ProcArgs.foldl_cons]
    apply ih
    cases p with
    | base => exact h
    | array =>
      obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp h
      exact Array.getElem?_push_lt hi

end LeanGen.Native
