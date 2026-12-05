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
      let outer := outer |> B.weakenMut
      B.seq (B.assign outer (B.u32 7))
        (outer |> B.dref |> B.add (B.dref inner) |> B.ret)

def weakened (B : Cde) : B.Stm Unit UInt32 :=
  B.newRef (B.u32 3) fun outer =>
    B.newRef (B.u32 100) fun _ =>
      outer |> B.dref |> B.weaken |> B.ret

example : (snapshot Semantics.backend |> Semantics.execute) = some 3 := by decide
example : (nested Semantics.backend |> Semantics.execute) = some 10 := by decide
example : (weakened Semantics.backend |> Semantics.execute) = some 3 := by decide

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
  fail_if_success have _ : backend.Exp Unit UInt32 := backend.modConst _x 0
  trivial

end

example (B : Cde) : B.index? (σ := Unit) USize.size = none := by simp [Cde.index?]

example (B : Cde) (n : Nat) (fits : n < USize.size) :
    B.index? (σ := Unit) n = some (B.index n fits) := by simp [Cde.index?, fits]

example (B : Cde) : B.index? (σ := Unit) (2 ^ 64) = none := by
  simp [Cde.index?, Nat.not_lt_of_ge USize.size_le]

example (n : Nat) (fits : n < USize.size) :
    (Semantics.backend.index n fits) () = some n := rfl

open Semantics (backend execute)

example : (backend.index 0 |> backend.arrayGet' (#[] : Array UInt32) |> backend.ret |> execute) = none := rfl

-- Binding a load evaluates it even when the continuation ignores its value.
example : (backend.arrayGet (#[] : Array UInt32) (backend.index 0) (fun _ => backend.u32 42 |> backend.ret)
    |> execute) = none := rfl

/-- Reversed loop bounds skip the out-of-bounds array read. -/
example :
    (backend.seq
      (backend.for_ (backend.index 3) (backend.index 1) fun i =>
        backend.arrayGet' (#[] : Array UInt32) i |> (backend.letL · (fun _ => backend.unit)))
      (backend.u32 42 |> backend.ret) |> execute) = some 42 := by decide

private abbrev checked : Cde := Semantics.checkedBackend 3

example : checked.while_ (checked.indexLt (checked.index 0) (checked.index 1)) checked.unit () =
    .error .timeout := rfl

example : checked.while_ (checked.indexLt (checked.index 1) (checked.index 0)) checked.unit () =
    .ok ((), ()) := rfl

example : checked.while_ (checked.indexLt (checked.index 0) (checked.index 1))
    (checked.arrayGet (#[] : Array UInt8) (checked.index 0) fun _ => checked.unit) () =
      .error .outOfBounds := rfl

example : Examples.Strymonas.Benchmarks.Kernel.decoding checked #[0, 0, 0] #[2] () =
    .ok (3, ()) := rfl

end LeanGen.Tests
