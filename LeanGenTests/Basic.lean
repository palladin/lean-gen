import LeanGen

set_option autoImplicit false

namespace LeanGen.Tests

open scoped LeanGen.Cde

-- This expansion holds for every final interpretation.
example (B : Cde) (input : B.Arr UInt32) :
    Examples.Strymonas.Benchmarks.Kernel.sumOfSquares B input =
      B.newRef (B.u32 0) fun sum =>
        B.seq (B.forArray input fun x => B.addAssign sum (B.mul x x)) (B.ret (B.dref sum)) := rfl

/-- A local constant captures the value before the subsequent assignment. -/
def snapshot (B : Cde) : B.Stm Unit UInt32 :=
  cde {
    let mut x : UInt32 := 3
    let saved := x
    x := 7
    return saved
  }

/-- Extending local state keeps the two mutable variables independent. -/
def nested (B : Cde) : B.Stm Unit UInt32 :=
  cde {
    let mut outer : UInt32 := 3
    let mut inner := outer
    outer := 7
    return inner + outer
  }

def weakened (B : Cde) : B.Stm Unit UInt32 :=
  B.newRef (B.u32 3) fun outer =>
    B.newRef (B.u32 100) fun _ =>
      outer |> B.dref |> B.weaken |> B.ret

example : (snapshot Semantics.backend |> Semantics.execute) = some 3 := by decide
example : (nested Semantics.backend |> Semantics.execute) = some 10 := by decide
example : (weakened Semantics.backend |> Semantics.execute) = some 3 := by decide

-- Helper arguments use the expected object type. Ordinary Lean arguments keep their host meaning.
example (B : Cde) (xs : B.Arr UInt8) (words : List UInt32)
    (toIndex : (byte : B.Exp Unit UInt8) → B.Exp Unit Nat) :
    (cde {
      let n := toIndex (byte := xs[0])
      let mut sum := B.u32 (words |>.foldl (· + ·) 0)
      for i in [1:n] do
        if i < 3 then sum += 1
        else if i == 5 then sum += 2
        else sum += 3
      return sum
    } : B.Stm Unit UInt32) =
      B.letL (toIndex (B.arrayGet' xs (B.index 0))) fun n =>
        B.newRef (B.u32 (words |>.foldl (· + ·) 0)) fun sum =>
          B.seq (B.for_ (B.index 1) (B.weaken n) fun i =>
            B.if_ (B.indexLt i (B.index 3)) (B.addAssign sum (B.u32 1))
              (B.if_ (B.indexEq i (B.index 5)) (B.addAssign sum (B.u32 2))
                (B.addAssign sum (B.u32 3)))) (B.ret (B.dref sum)) := rfl

example (B : Cde) : (cde {} : B.Stm Unit Unit) = B.unit := rfl

example (B : Cde) (_xs : B.Arr UInt32) (_done : B.Exp Unit Unit) : True := by
  fail_if_success have _ : B.Stm Unit UInt32 := cde { let x : UInt32 := 1; x := 2; return x }
  fail_if_success have _ : B.Stm Unit UInt32 := cde { return 1; return 2 }
  fail_if_success have _ : B.Stm Unit Unit := cde { for _ in _xs do return _done }
  fail_if_success have _ : B.Stm Unit Nat := cde { return 4294967296 }
  trivial

-- Mixed precision is explicit at the assignment and argument boundaries.
example (B : Cde) [CdeEx B] (_signed : B.Arr Int16) (_gains : B.Arr Float32) : True := by
  fail_if_success have _ : B.Stm Unit Int16 := cde { return _gains[0] + _signed[0] }
  fail_if_success have _ : B.Stm Unit UInt64 := cde {
    let mut acc : UInt64 := 0
    acc := _signed[0]
    return acc
  }
  trivial

private def mixedLocals (B : Cde) [CdeEx B] : B.Stm Unit Float :=
  cde {
    let mut count : Int16 := -3
    let mut gain : Float32 := 1.5
    let saved := count
    count := 7
    gain += CdeEx.cast B Float32 count
    return CdeEx.cast B Float (CdeEx.cast B Float32 saved * gain)
  }

#guard (Semantics.execute (mixedLocals Semantics.backend)).map Float.toBits == some (-25.5 : Float).toBits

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
