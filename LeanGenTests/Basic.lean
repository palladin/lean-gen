import LeanGen

set_option autoImplicit false

namespace LeanGen.Tests

open scoped LeanGen.Cde

-- The same scalar family supplies the initial literal and the arithmetic inside the loop.
example {α : Type} [k : Cde.HasScalar α] [OfNat α 0] (C : Cde) (input : C.Arr α) :
    let n := C.num k.type
    Examples.Strymonas.Benchmarks.Kernel.sumOfSquares C input =
      C.newRef (n.lit 0) fun sum =>
        C.seq (C.forArray input fun x => C.assign sum (n.add (C.dref sum) (n.mul x x)))
          (C.ret (C.dref sum)) := rfl

/-- A local constant captures the value before the subsequent assignment. -/
def snapshot (C : Cde) : C.Stm Unit UInt32 :=
  cde {
    let mut x : UInt32 := 3
    let saved := x
    x := 7
    return saved
  }

/-- Extending local state keeps the two mutable variables independent. -/
def nested (C : Cde) : C.Stm Unit UInt32 :=
  cde {
    let mut outer : UInt32 := 3
    let mut inner := outer
    outer := 7
    return inner + outer
  }

def weakened (C : Cde) : C.Stm Unit UInt32 :=
  C.newRef (C.u32 3) fun outer =>
    C.newRef (C.u32 100) fun _ =>
      outer |> C.dref |> C.weaken |> C.ret

example : (snapshot Semantics.backend |> Semantics.execute) = some 3 := by decide
example : (nested Semantics.backend |> Semantics.execute) = some 10 := by decide
example : (weakened Semantics.backend |> Semantics.execute) = some 3 := by decide

-- Helper arguments use the expected object type. Ordinary Lean arguments keep their host meaning.
example (C : Cde) (xs : C.Arr UInt8) (words : List UInt32)
    (toIndex : (byte : C.Exp Unit UInt8) → C.Exp Unit Nat) :
    (cde {
      let n := toIndex (byte := xs[0])
      let mut sum := C.u32 (words |>.foldl (· + ·) 0)
      for i in [1:n] do
        if i < 3 then sum += 1
        else if i == 5 then sum += 2
        else sum += 3
      return sum
    } : C.Stm Unit UInt32) =
      C.letL (toIndex (C.arrayGet' xs (C.index 0))) fun n =>
        C.newRef (C.u32 (words |>.foldl (· + ·) 0)) fun sum =>
          C.seq (C.for_ (C.index 1) (C.weaken n) fun i =>
            C.if_ (C.indexLt i (C.index 3)) (C.addAssign sum (C.u32 1))
              (C.if_ (C.indexEq i (C.index 5)) (C.addAssign sum (C.u32 2))
                (C.addAssign sum (C.u32 3)))) (C.ret (C.dref sum)) := rfl

example (C : Cde) : (cde {} : C.Stm Unit Unit) = C.unit := rfl

example (C : Cde) (_xs : C.Arr UInt32) (_done : C.Exp Unit Unit) : True := by
  fail_if_success have _ : C.Stm Unit UInt32 := cde { let x : UInt32 := 1; x := 2; return x }
  fail_if_success have _ : C.Stm Unit UInt32 := cde { return 1; return 2 }
  fail_if_success have _ : C.Stm Unit Unit := cde { for _ in _xs do return _done }
  fail_if_success have _ : C.Stm Unit Nat := cde { return 4294967296 }
  trivial

-- Mixed precision is explicit at the assignment and argument boundaries.
example (C : Cde) (_signed : C.Arr Int16) (_gains : C.Arr Float32) : True := by
  fail_if_success have _ : C.Stm Unit Int16 := cde { return _gains[0] + _signed[0] }
  fail_if_success have _ : C.Stm Unit UInt64 := cde {
    let mut acc : UInt64 := 0
    acc := _signed[0]
    return acc
  }
  trivial

private def mixedLocals (C : Cde) : C.Stm Unit Float :=
  cde {
    let mut count : Int16 := -3
    let mut gain : Float32 := 1.5
    let saved := count
    count := 7
    gain += C.cast Float32 count
    return C.cast Float (C.cast Float32 saved * gain)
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

example (C : Cde) : C.index? (σ := Unit) USize.size = none := by simp [Cde.index?]

example (C : Cde) (n : Nat) (fits : n < USize.size) :
    C.index? (σ := Unit) n = some (C.index n fits) := by simp [Cde.index?, fits]

example (C : Cde) : C.index? (σ := Unit) (2 ^ 64) = none := by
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
