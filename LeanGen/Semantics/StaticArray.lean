import LeanGen.Semantics

/-! Correctness of the balanced lookup for generator-known tables. -/

set_option autoImplicit false

namespace LeanGen.Semantics

variable {env : Cde.Dim.Env} {memory : Type}
variable {Γ : Cde.Region} {k : Cde.Scalar} {n : Nat}

private theorem select_ok (xs : Cde.StaticArray k n)
    (i : (backendWith env memory).Exp Γ .index) (s : Γ.denoteWith (.ofEnv env memory))
    {j : Nat} (value : i s = .ok j) (valid : j < n) (lo hi : Nat) (hl : lo ≤ j) (hh : j < hi) :
    xs.select (backendWith env memory) i lo hi s = .ok xs.values[j] := by
  induction lo, hi using Cde.StaticArray.select.induct with
  | case1 lo hi h mid left right =>
    rw [Cde.StaticArray.select.eq_1, ite_eq_left h]
    let C := backendWith env memory
    change (do
      let valid ← (do return decide ((← i s) < mid))
      if valid then xs.select C i lo mid s else xs.select C i mid hi s) = _
    rw [value, bind_ok]
    by_cases test : j < mid
    · simpa [test] using left hl test
    · simpa [test] using right (by omega) hh
  | case2 lo hi h =>
    rw [Cde.StaticArray.select.eq_1, ite_eq_right h, show lo = j by omega,
      Array.getElem?_eq_getElem (by simpa using valid : j < xs.values.toArray.size)]
    rfl

/-- A generated constant lookup has precisely the result and fault behavior
of a checked read from the original Lean array. -/
theorem static_get (xs : Cde.StaticArray k n)
    (i : (backendWith env memory).Exp Γ .index) (s : Γ.denoteWith (.ofEnv env memory)) :
    (backendWith env memory).staticGet xs i s = (do let j ← i s; readElement xs.values.toArray[j]?) := by
  change (do
    let valid ← (do return decide ((← i s) < n))
    if valid then xs.select (backendWith env memory) i 0 n s
    else throw Fault.outOfBounds) = _
  cases value : i s with
  | error e => rfl
  | ok j =>
    by_cases valid : j < n
    · simp [valid, select_ok xs i s value valid 0 n (Nat.zero_le _) valid,
        readElement]
    · simp [valid, readElement]

end LeanGen.Semantics
