import LeanGen
import LeanGenTests.Fixtures.SumOfSquares.Kernel

set_option autoImplicit false

namespace LeanGen.Tests

open scoped LeanGen.Cde

-- Object type codes determine the values seen by the semantic interpreter.
example {t : Cde.Ty} {σ : Cde.Region} : Semantics.backend.Exp σ t = (σ.denote → Except Semantics.Fault t.denote) := rfl
example {t : Cde.Ty} {σ : Cde.Region} :
    Semantics.backend.Stm σ t = (σ.denote → Except Semantics.Fault (t.denote × σ.denote)) := rfl

example (C : Cde) (x : C.Exp .empty .u64) : C.Stm .empty .u64 := by
  fail_if_success have _ : Type := C.Exp .empty String
  fail_if_success have _ : Type := C.Stm .empty (List UInt64)
  fail_if_success have _ : Type := C.Exp .empty (.array 2 UInt64)
  fail_if_success have _ : Type := C.Local .empty UInt64
  exact C.ret x

-- The same scalar family supplies the initial literal and the arithmetic inside the loop.
example {k : Cde.Scalar} {length} (C : Cde) (input : C.Exp .empty (.array length (.scalar k))) :
    let n := C.num k
    LeanGenTests.Fixtures.SumOfSquares.Kernel.sumOfSquares C input =
      C.withLocal (n.lit (k.ofNat 0)) fun sum =>
        C.seq (C.forArray (C.weaken input) fun x => C.assign sum (n.add (C.dref sum) (n.mul x x)))
          (C.ret (C.dref sum)) := rfl

/-- A local constant captures the value before the subsequent assignment. -/
def snapshot (C : Cde) : C.Stm .empty .u32 :=
  cde {
    let mut x : .u32 := 3
    let saved := x
    x := 7
    return saved
  }

/-- Extending local state keeps the two mutable variables independent. -/
def nested (C : Cde) : C.Stm .empty .u32 :=
  cde {
    let mut outer : .u32 := 3
    let mut inner := outer
    outer := 7
    return inner + outer
  }

def weakened (C : Cde) : C.Stm .empty .u32 :=
  C.withLocal (C.u32 3) fun outer =>
    C.withLocal (C.u32 100) fun _ =>
      outer |> C.dref |> C.weaken |> C.ret

example : (snapshot Semantics.backend |> Semantics.execute) = .ok 3 := rfl
example : (nested Semantics.backend |> Semantics.execute) = .ok 10 := rfl
example : (weakened Semantics.backend |> Semantics.execute) = .ok 3 := rfl

-- Helper arguments use the expected object type. Ordinary Lean arguments keep their host meaning.
example (C : Cde) (xs : C.Exp .empty (.array 1 .u8)) (words : List UInt32)
    (toIndex : (byte : C.Exp .empty .u8) → C.Exp .empty .index) :
    (cde {
      let n := toIndex (byte := xs[0])
      let mut sum := C.u32 (words |>.foldl (· + ·) 0)
      for i in [1:n] do
        if i < 3 then sum += 1
        else if i == 5 then sum += 2
        else sum += 3
      return sum
    } : C.Stm .empty .u32) =
      C.letL (toIndex (C.arrayGet' xs (C.fin ⟨0, by decide⟩))) fun n =>
        C.withLocal (C.u32 (words |>.foldl (· + ·) 0)) fun sum =>
          C.seq (C.for_ (C.index 1) (C.weaken n) fun i =>
            C.if_ (C.indexLt i (C.index 3)) (C.addAssign sum (C.u32 1))
              (C.if_ (C.indexEq i (C.index 5)) (C.addAssign sum (C.u32 2))
                (C.addAssign sum (C.u32 3)))) (C.ret (C.dref sum)) := rfl

example (C : Cde) : (cde {} : C.Stm .empty .unit) = C.unit := rfl

example (C : Cde) (_xs : C.Exp .empty (.array 1 .u32)) (_done : C.Exp .empty .unit) : True := by
  fail_if_success have _ : C.Stm .empty .u32 := cde { let x : .u32 := 1; x := 2; return x }
  fail_if_success have _ : C.Stm .empty .u32 := cde { return 1; return 2 }
  fail_if_success have _ : C.Stm .empty .unit := cde { for _ in _xs do return _done }
  fail_if_success have _ : C.Stm .empty .index := cde { return 4294967296 }
  trivial

-- Mixed precision is explicit at the assignment and argument boundaries.
example (C : Cde) (_signed : C.Exp .empty (.array 1 .i16)) (_gains : C.Exp .empty (.array 1 .f32)) : True := by
  fail_if_success have _ : C.Stm .empty .i16 := cde { return _gains[0] + _signed[0] }
  fail_if_success have _ : C.Stm .empty .u64 := cde {
    let mut acc : .u64 := 0
    acc := _signed[0]
    return acc
  }
  trivial

private def mixedLocals (C : Cde) : C.Stm .empty .f64 :=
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
open VerifiedCCde (backend)

-- The CdeTop signature preserves both the argument element and return types.
example (p : CdeTop.Kernel [.array .u64] .u64) : Except String VerifiedCCde.Checked := by
  fail_if_success exact VerifiedCCde.compileKernel (ps := [.array .i64]) "squares" p
  fail_if_success exact VerifiedCCde.compileKernel (r := .i64) "squares" p
  exact VerifiedCCde.compileKernel "squares" p

-- These conversions must stay ill-typed after specializing a kernel to the C AST backend.
example (_p : backend.Exp .empty .bool) (_x : backend.Exp .empty .u32)
    (_r : backend.Local .empty .u32) (_s : backend.Stm .empty .bool)
    (_a : backend.Exp .empty (.array (.param 0) .bool)) : True := by
  fail_if_success have _ : backend.Exp .empty .u32 := _p
  fail_if_success have _ : backend.Local .empty .u32 := _x
  fail_if_success have _ : backend.Exp .empty .u32 := _r
  fail_if_success have _ : backend.Stm .empty .u32 := _s
  fail_if_success have _ : backend.Exp .empty (.array (.param 0) .u32) := _a
  fail_if_success have _ : backend.Exp (.local .u32 .empty) .u32 := _x
  fail_if_success have _ : backend.Local (.local .u32 .empty) .u32 := _r
  fail_if_success have _ : backend.Stm (.local .u32 .empty) .bool := _s
  fail_if_success have _ : backend.Exp .empty .index := backend.index (2 ^ 64)
  fail_if_success have _ : backend.Exp .empty .u32 := backend.modConst _x 0
  trivial

end

example (C : Cde) : C.index? (σ := .empty) USize.size = none := by simp [Cde.index?]

example (C : Cde) (n : Nat) (fits : n < USize.size) :
    C.index? (σ := .empty) n = some (C.index n fits) := by simp [Cde.index?, fits]

example (C : Cde) : C.index? (σ := .empty) (2 ^ 64) = none := by
  simp [Cde.index?, Nat.not_lt_of_ge USize.size_le]

example (n : Nat) (fits : n < USize.size) :
    (Semantics.backend.index (σ := .empty) n fits) () = .ok n := rfl

open Semantics (backend execute)

example : (backend.index 0 |> backend.getAtIndex (Semantics.array (t := .u32) #[]) |> backend.ret |> execute) =
    .error .outOfBounds := rfl

-- Automatic construction also works before the signedness and width are known.
example (k : Cde.IntType) : CdeTop.Kernel [.base (.int k), .base (.int k)] (.int k) :=
  .of fun C => C.argBase "x" fun x => C.argBase "y" fun y =>
    C.procBody <| cde { return (x <<< y) ||| (x >>> y) }

-- Object operators stay typed even when nested inside short-circuiting expressions.
private def conditions (C : Cde) (x y : C.Exp .empty .i32) : C.Stm .empty .bool :=
  cde { return !false && x <= y && y ≥ x && (x != y || true) }

example : execute (conditions backend (backend.int 3) (backend.int 3)) = .ok true := rfl
example : execute (conditions backend (backend.int 3) (backend.int 2)) = .ok false := rfl

example (C : Cde) (_f : C.Exp .empty .f32) (_i : C.Exp .empty .i32) : True := by
  fail_if_success have _ := C.logAnd _f _f
  fail_if_success have _ := C.shiftLeft _f _f
  fail_if_success have _ := C.mod _f _f
  fail_if_success have _ := C.sin _i
  fail_if_success have _ := C.truncate _i
  trivial

example : execute (backend.withAccumulator (backend.int Int32.minValue) fun x =>
    backend.decr x) = .ok Int32.maxValue := rfl

-- Minimum and maximum must compare in the signedness of the operands.
example : execute (backend.ret (backend.imin (backend.int 1) (backend.int (-1)))) = .ok (-1) := rfl
example : execute (backend.ret (backend.imax (backend.u32 0xffffffff) (backend.u32 1))) =
    .ok 0xffffffff := rfl
example : execute (backend.ret (backend.modConst (backend.u32 17) 5)) = .ok 2 := rfl

example (x : Int32) :
    execute (backend.ret (backend.ofInt .i64 (backend.int x))) = .ok x.toInt64 := rfl

example (x : Float32) :
    execute (backend.ret (backend.truncate (backend.lit (k := .f32) x))) = .ok x.toInt32 := rfl

-- Bitwise AND is strict even when its left operand is zero.
example : execute (backend.ret (backend.logAnd (backend.int 0)
    (backend.check (backend.bool false) (backend.int 7)))) = .error .outOfBounds := rfl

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

-- There is exactly one iteration. Letting the index wrap would exhaust the fuel.
#guard execute (checked.withAccumulator (checked.int 0) fun count =>
  checked.forInt (checked.int (Int32.maxValue - 1)) (checked.int Int32.maxValue)
    (fun _ => checked.incr (checked.weakenLocal count)) (step := checked.int 3)) matches .ok 1

-- The continuation makes the next guard invalid. It must exit without reading it.
#guard execute (checked.withAccumulator (checked.int 0) fun count =>
  checked.cloop (fun (_ : Unit) => checked.incr (checked.weakenLocal count))
    (some (checked.check (checked.equal (checked.dref count) (checked.int 0)) (checked.bool true)))
    (fun finish => finish ())) matches .ok 1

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

example : checked.while_ (σ := .empty) (checked.indexLt (checked.index 1) (checked.index 0)) checked.unit () =
    .ok ((), ()) := rfl

example : checked.while_ (σ := .empty) (checked.indexLt (checked.index 0) (checked.index 1))
    (checked.arrayGet (t := .u8) (n := 0) (fun _ => .ok #v[]) (checked.checkFin 0 (checked.index 0)) fun _ => checked.unit) () =
      .error .outOfBounds := rfl

example : Examples.Strymonas.Benchmarks.Kernel.decoding checked (n := 3) (m := 1) (fun _ => .ok #v[0, 0, 0]) (fun _ => .ok #v[2]) () =
    .ok (3, ()) := rfl

example (x y : UInt32) :
    (Semantics.backend.logAnd (σ := .empty) (Semantics.backend.u32 x) (Semantics.backend.u32 y)) () =
      .ok (x &&& y) := rfl

/-- Both a literal and a bound word must retain unsigned 32-bit arithmetic. -/
private def wideProduct (C : CdeTop) : C.Proc [.base .u32] .u32 :=
  C.argBase "flag" fun flag =>
    let m := C.u32 0xffffffff
    let chosen := C.cond (C.equal flag (C.u32 0)) m (C.u32 0xfffffffe)
    C.procBody <| C.letL (C.mul (C.cast .u32 m) m) fun square =>
      C.letL m fun factor => C.ret (C.add square (C.mul chosen factor))

example : ((Semantics.runProc "wide_product" wideProduct).map (fun f => (f 0, f 1))) =
    .ok (.ok 2, .ok 3) := by rfl'

end LeanGen.Tests
