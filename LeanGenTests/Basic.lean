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

example : Semantics.execute
    (Semantics.backend.ret
      (Semantics.backend.arrayGet' ([] : List UInt32) (Semantics.backend.index 0))) = none := rfl

/-- Reversed loop bounds execute no body, so even this invalid dref is skipped. -/
example : Semantics.execute
    (Semantics.backend.seq
      (Semantics.backend.for_ (Semantics.backend.index 3) (Semantics.backend.index 1)
        (fun i => Semantics.backend.letL
          (Semantics.backend.arrayGet' ([] : List UInt32) i)
          (fun _ => Semantics.backend.unit)))
      (Semantics.backend.ret (Semantics.backend.u32 42))) = some 42 := by decide

end LeanGen.Tests
