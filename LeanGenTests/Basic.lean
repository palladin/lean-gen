import LeanGen

set_option autoImplicit false

namespace LeanGen.Tests

/-- A local constant captures the value before the subsequent assignment. -/
def snapshot (B : Cde) : B.Stm Unit UInt32 :=
  B.newRef (B.u32 3) fun x =>
    B.letL (B.dref x) fun saved =>
      B.seq (B.assign x (B.u32 7)) (B.ret saved)

/-- Extending local state keeps the two mutable variables independent. -/
def nested (B : Cde) : B.Stm Unit UInt32 :=
  B.newRef (B.u32 3) fun outer =>
    B.newRef (B.dref outer) fun inner =>
      B.seq (B.assign (B.weakenMut outer) (B.u32 7))
        (B.ret (B.add (B.dref inner) (B.dref (B.weakenMut outer))))

def weakened (B : Cde) : B.Stm Unit UInt32 :=
  B.newRef (B.u32 3) fun outer =>
    B.newRef (B.u32 100) fun _ =>
      B.ret (B.weaken (B.dref outer))

example : Semantics.execute (snapshot Semantics.backend) = some 3 := by decide
example : Semantics.execute (nested Semantics.backend) = some 10 := by decide
example : Semantics.execute (weakened Semantics.backend) = some 3 := by decide

section
open CCde (backend)

-- These conversions must stay ill-typed after specializing a kernel to C.
example (_p : backend.Exp Unit Bool) (_x : backend.Exp Unit UInt32)
    (_r : backend.Mut Unit UInt32) (_s : backend.Stm Unit Bool)
    (_a : backend.Arr Bool) : True := by
  fail_if_success have _ : backend.Exp Unit UInt32 := _p
  fail_if_success have _ : backend.Mut Unit UInt32 := _x
  fail_if_success have _ : backend.Exp Unit UInt32 := _r
  fail_if_success have _ : backend.Stm Unit UInt32 := _s
  fail_if_success have _ : backend.Arr UInt32 := _a
  fail_if_success have _ : backend.Exp (UInt32 × Unit) UInt32 := _x
  fail_if_success have _ : backend.Mut (UInt32 × Unit) UInt32 := _r
  fail_if_success have _ : backend.Stm (UInt32 × Unit) Bool := _s
  fail_if_success have _ : backend.Exp Unit Nat := backend.index (2 ^ 64)
  trivial

end

example (B : Cde) : B.index? (σ := Unit) USize.size = none := by simp [Cde.index?]

example (B : Cde) (n : Nat) (fits : n < USize.size) :
    B.index? (σ := Unit) n = some (B.index n fits) := by simp [Cde.index?, fits]

example (B : Cde) : B.index? (σ := Unit) (2 ^ 64) = none := by
  simp [Cde.index?, Nat.not_lt_of_ge USize.size_le]

example (n : Nat) (fits : n < USize.size) :
    (Semantics.backend.index n fits) () = some n := rfl

example : Semantics.execute
    (Semantics.backend.ret
      (Semantics.backend.arrayGet' #[] (Semantics.backend.index 0))) = none := rfl

-- Binding a load evaluates it even when the continuation ignores its value.
example : Semantics.execute
    (Semantics.backend.arrayGet #[] (Semantics.backend.index 0)
      (fun _ => Semantics.backend.ret (Semantics.backend.u32 42))) = none := rfl

/-- Reversed loop bounds skip the out-of-bounds array read. -/
example : Semantics.execute
    (Semantics.backend.seq
      (Semantics.backend.for_ (Semantics.backend.index 3) (Semantics.backend.index 1)
        (fun i => Semantics.backend.letL
          (Semantics.backend.arrayGet' #[] i)
          (fun _ => Semantics.backend.unit)))
      (Semantics.backend.ret (Semantics.backend.u32 42))) = some 42 := by decide

end LeanGen.Tests
