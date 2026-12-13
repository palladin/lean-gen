import LeanGen.Semantics

/-! Correctness of the balanced lookup for generator-known tables. -/

set_option autoImplicit false

namespace LeanGen.Semantics

variable {Γ : Cde.Region} {k : Cde.Scalar} {n : Nat}

private theorem select_ok (xs : Cde.StaticArray k n) (i : backend.Exp Γ .index) (s : Γ.denote)
    {j : Nat} (value : i s = .ok j) (valid : j < n) (lo hi : Nat) (hl : lo ≤ j) (hh : j < hi) :
    xs.select backend i lo hi s = .ok xs.values[j] := by
  induction lo, hi using Cde.StaticArray.select.induct with
  | case1 lo hi h mid left right =>
    rw [Cde.StaticArray.select.eq_1, ite_eq_left h]
    have testValue : backend.indexLt i (backend.dim (.fixed mid)) s = .ok (decide (j < mid)) := by
      simp only [indexLt_apply, value, bind_ok]
      rfl
    change backend.cond (backend.indexLt i (backend.dim (.fixed mid)))
      (xs.select backend i lo mid) (xs.select backend i mid hi) s = _
    rw [cond_apply, testValue]
    by_cases test : j < mid
    · simpa [test] using left hl test
    · simpa [test] using right (by omega) hh
  | case2 lo hi h =>
    rw [Cde.StaticArray.select.eq_1, ite_eq_right h, show lo = j by omega,
      Array.getElem?_eq_getElem (by simpa using valid : j < xs.values.toArray.size)]
    rfl

/-- A generated constant lookup has precisely the result and fault behavior
of a checked read from the original Lean array. -/
theorem static_get (xs : Cde.StaticArray k n) (i : backend.Exp Γ .index) (s : Γ.denote) :
    backend.staticGet xs i s = (do let j ← i s; readElement xs.values.toArray[j]?) := by
  rw [Cde.staticGet, check_apply, indexLt_apply]
  have len : backend.dim (.fixed n) s = .ok n := rfl
  rw [len]
  cases value : i s with
  | error e => rfl
  | ok j =>
    by_cases valid : j < n
    · simp [valid, select_ok xs i s value valid 0 n (Nat.zero_le _) valid,
        readElement]
    · simp [valid, readElement]

end LeanGen.Semantics
