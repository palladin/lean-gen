import LeanGen

set_option autoImplicit false

namespace LeanGen.Tests

open scoped LeanGen.Cde

-- Object type codes determine the values seen by the semantic interpreter.
example {t : Cde.Ty} {σ : Type} : Semantics.backend.Exp σ t = (σ → Except Semantics.Fault t.denote) := rfl
example {t : Cde.Ty} {σ : Type} :
    Semantics.backend.Stm σ t = (σ → Except Semantics.Fault (t.denote × σ)) := rfl

example (C : Cde) (x : C.Exp Unit .u64) : C.Stm Unit .u64 := by
  fail_if_success have _ : Type := C.Exp Unit String
  fail_if_success have _ : Type := C.Stm Unit (List UInt64)
  fail_if_success have _ : Type := C.Exp Unit (.array 2 UInt64)
  fail_if_success have _ : Type := C.Local Unit UInt64
  exact C.ret x

-- The same scalar family supplies the initial literal and the arithmetic inside the loop.
example {k : Cde.Scalar} {length : Cde.Extent} (C : Cde) (input : C.Exp Unit (.array length (.scalar k))) :
    let n := C.num k
    Examples.Strymonas.Benchmarks.Kernel.sumOfSquares C input =
      C.withLocal (n.lit (k.ofNat 0)) fun sum =>
        C.seq (C.forArray (C.weaken input) fun x => C.assign sum (n.add (C.dref sum) (n.mul x x)))
          (C.ret (C.dref sum)) := rfl

/-- A local constant captures the value before the subsequent assignment. -/
def snapshot (C : Cde) : C.Stm Unit .u32 :=
  cde {
    let mut x : .u32 := 3
    let saved := x
    x := 7
    return saved
  }

/-- Extending local state keeps the two mutable variables independent. -/
def nested (C : Cde) : C.Stm Unit .u32 :=
  cde {
    let mut outer : .u32 := 3
    let mut inner := outer
    outer := 7
    return inner + outer
  }

def weakened (C : Cde) : C.Stm Unit .u32 :=
  C.withLocal (C.u32 3) fun outer =>
    C.withLocal (C.u32 100) fun _ =>
      outer |> C.dref |> C.weaken |> C.ret

example : (snapshot Semantics.backend |> Semantics.execute) = .ok 3 := rfl
example : (nested Semantics.backend |> Semantics.execute) = .ok 10 := rfl
example : (weakened Semantics.backend |> Semantics.execute) = .ok 3 := rfl

-- Helper arguments use the expected object type. Ordinary Lean arguments keep their host meaning.
example (C : Cde) (xs : C.Exp Unit (.array 1 .u8)) (words : List UInt32)
    (toIndex : (byte : C.Exp Unit .u8) → C.Exp Unit .index) :
    (cde {
      let n := toIndex (byte := xs[0])
      let mut sum := C.u32 (words |>.foldl (· + ·) 0)
      for i in [1:n] do
        if i < 3 then sum += 1
        else if i == 5 then sum += 2
        else sum += 3
      return sum
    } : C.Stm Unit .u32) =
      C.letL (toIndex (C.arrayGet' xs (C.fin ⟨0, by decide⟩))) fun n =>
        C.withLocal (C.u32 (words |>.foldl (· + ·) 0)) fun sum =>
          C.seq (C.for_ (C.index 1) (C.weaken n) fun i =>
            C.if_ (C.indexLt i (C.index 3)) (C.addAssign sum (C.u32 1))
              (C.if_ (C.indexEq i (C.index 5)) (C.addAssign sum (C.u32 2))
                (C.addAssign sum (C.u32 3)))) (C.ret (C.dref sum)) := rfl

example (C : Cde) : (cde {} : C.Stm Unit .unit) = C.unit := rfl

example (C : Cde) (_xs : C.Exp Unit (.array 1 .u32)) (_done : C.Exp Unit .unit) : True := by
  fail_if_success have _ : C.Stm Unit .u32 := cde { let x : .u32 := 1; x := 2; return x }
  fail_if_success have _ : C.Stm Unit .u32 := cde { return 1; return 2 }
  fail_if_success have _ : C.Stm Unit .unit := cde { for _ in _xs do return _done }
  fail_if_success have _ : C.Stm Unit .index := cde { return 4294967296 }
  trivial

-- Mixed precision is explicit at the assignment and argument boundaries.
example (C : Cde) (_signed : C.Exp Unit (.array 1 .i16)) (_gains : C.Exp Unit (.array 1 .f32)) : True := by
  fail_if_success have _ : C.Stm Unit .i16 := cde { return _gains[0] + _signed[0] }
  fail_if_success have _ : C.Stm Unit .u64 := cde {
    let mut acc : .u64 := 0
    acc := _signed[0]
    return acc
  }
  trivial

private def mixedLocals (C : Cde) : C.Stm Unit .f64 :=
  cde {
    let mut count : .i16 := -3
    let mut gain : .f32 := 1.5
    let saved := count
    count := 7
    gain += C.cast .f32 count
    return C.cast .f64 (C.cast .f32 saved * gain)
  }

#guard match Semantics.execute (mixedLocals Semantics.backend) with
  | .ok value => value.toBits == (-25.5 : Float).toBits
  | .error _ => false

section
open CCde (backend)

-- A C signature checks both the array element and the result against the kernel.
example (kernel : CCde.ArrayArg 0 .u64 → backend.Stm Unit .u64) : String := by
  fail_if_success exact CCde.renderArray .i64 .u64 "squares" kernel
  fail_if_success exact CCde.renderArray .u64 .i64 "squares" kernel
  exact CCde.renderArray .u64 .u64 "squares" kernel

-- These conversions must stay ill-typed after specializing a kernel to C.
example (_p : backend.Exp Unit .bool) (_x : backend.Exp Unit .u32)
    (_r : backend.Local Unit .u32) (_s : backend.Stm Unit .bool)
    (_a : CCde.ArrayArg 0 .bool) : True := by
  fail_if_success have _ : backend.Exp Unit .u32 := _p
  fail_if_success have _ : backend.Local Unit .u32 := _x
  fail_if_success have _ : backend.Exp Unit .u32 := _r
  fail_if_success have _ : backend.Stm Unit .u32 := _s
  fail_if_success have _ : CCde.ArrayArg 0 .u32 := _a
  fail_if_success have _ : backend.Exp (UInt32 × Unit) .u32 := _x
  fail_if_success have _ : backend.Local (UInt32 × Unit) .u32 := _r
  fail_if_success have _ : backend.Stm (UInt32 × Unit) .bool := _s
  fail_if_success have _ : backend.Exp Unit .index := backend.index (2 ^ 64)
  fail_if_success have _ : backend.Exp Unit .u32 := backend.modConst _x 0
  trivial

end

example (C : Cde) : C.index? (σ := Unit) USize.size = none := by simp [Cde.index?]

example (C : Cde) (n : Nat) (fits : n < USize.size) :
    C.index? (σ := Unit) n = some (C.index n fits) := by simp [Cde.index?, fits]

example (C : Cde) : C.index? (σ := Unit) (2 ^ 64) = none := by
  simp [Cde.index?, Nat.not_lt_of_ge USize.size_le]

example (n : Nat) (fits : n < USize.size) :
    (Semantics.backend.index n fits) () = .ok n := rfl

open Semantics (backend execute)

example : (backend.index 0 |> backend.getAtIndex (Semantics.array (t := .u32) #[]) |> backend.ret |> execute) =
    .error .outOfBounds := rfl

-- Binding a load evaluates it even when the continuation ignores its value.
example : (backend.arrayGet (Semantics.array (t := .u32) #[]) (backend.checkFin 0 (backend.index 0)) (fun _ => backend.u32 42 |> backend.ret)
    |> execute) = .error .outOfBounds := rfl

/-- Reversed loop bounds skip the out-of-bounds array read. -/
example :
    (backend.seq
      (backend.for_ (backend.index 3) (backend.index 1) fun i =>
        backend.getAtIndex (Semantics.array (t := .u32) #[]) i |> (backend.letL · (fun _ => backend.unit)))
      (backend.u32 42 |> backend.ret) |> execute) = .ok 42 := rfl

private abbrev checked : Cde := Semantics.checkedBackend 3

-- An invalid guard or body propagates its read fault through an unbounded while loop.
example : (backend.while_ (backend.getAtIndex (Semantics.array (t := .bool) #[]) (backend.index 0)) backend.unit
    |> execute) = .error .outOfBounds := by
  change (Prod.fst <$> Semantics.whileLoop _ _ ()) = _
  rw [Semantics.whileLoop.eq_1]
  rfl

example : (backend.while_ (backend.indexLt (backend.index 0) (backend.index 1))
    (backend.arrayGet (Semantics.array (t := .u8) #[]) (backend.checkFin 0 (backend.index 0)) fun _ => backend.unit)
    |> execute) = .error .outOfBounds := by
  change (Prod.fst <$> Semantics.whileLoop _ _ ()) = _
  rw [Semantics.whileLoop.eq_1]
  rfl

example : (checked.while_ (checked.indexLt (checked.index 0) (checked.index 1)) checked.unit
    |> execute) = .error .timeout := rfl

example : checked.while_ (checked.indexLt (checked.index 1) (checked.index 0)) checked.unit () =
    .ok ((), ()) := rfl

example : checked.while_ (checked.indexLt (checked.index 0) (checked.index 1))
    (checked.arrayGet (t := .u8) (n := 0) (fun _ => .ok #v[]) (checked.checkFin 0 (checked.index 0)) fun _ => checked.unit) () =
      .error .outOfBounds := rfl

example : Examples.Strymonas.Benchmarks.Kernel.decoding checked (n := 3) (m := 1) (fun _ => .ok #v[0, 0, 0]) (fun _ => .ok #v[2]) () =
    .ok (3, ()) := rfl

end LeanGen.Tests
