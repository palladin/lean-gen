import LeanGen.Examples.Procedures.Correctness
import LeanGenTests.CCall

set_option autoImplicit false

namespace LeanGenTests.Procedures

open LeanGen LeanGen.Testing LeanGen.Examples.Procedures
open scoped LeanGen.Cde

private def checkEntry {ps : List CdeTop.Param} {Input : Type} [Repr Input]
    [Plausible.Arbitrary Input] [Plausible.Shrinkable Input] (dir : System.FilePath)
    (mode : CCall.CompilerMode) (config : Configuration) (name : String)
    (program : CCde.top.Module (CdeTop.Ref CCde.top ps .u64))
    (spec : Input → UInt64) (lower : Input → CCall.ProcArgs ps) (edges : Array Input) : IO Nat := do
  let compiled ← CCall.compileModule dir mode program
  let test : Differential Input UInt64 (CCall.ProcArgs ps) UInt64 := {
    spec, adapter := { lower, liftResult := .ok }, invokeMany := compiled.invokeMany }
  let report ← test.run config edges
  checkReport name compiled (CCall.encodeProc ps) mode config test report

-- A scalar callee cannot be applied to an array or used as a statement.
example (C : CdeTop) (square : Unary C) (_xs : C.Exp Unit (.array 2 .u64))
    (x : C.Exp Unit .u64) : C.Stm Unit .u64 := by
  fail_if_success exact C.ret (square _xs)
  fail_if_success exact square x
  exact C.ret (square x)

example (f : CCde.top.Symbol [.base .u64] .u64) : CCde.top.Symbol [.base .u64] .u64 := by
  fail_if_success have _ : CCde.top.Symbol [.array .u32] .u64 := f
  exact f

private def linkedSource := (CCde.ppModule (procedures CCde.top)).toOption.getD ""

#guard (linkedSource.splitOn "uint64_t square(").length == 2
#guard (linkedSource.splitOn "square(x)").length == 3

#guard !(CCde.ppModule (do
  let _ ← CCde.top.define "square" (Kernel.square CCde.top)
  CCde.top.define "square" (Kernel.square CCde.top))).isOk

-- A reference from another module must resolve to the definition its caller used.
private def foreignCaller : Except String String := do
  let square ← (CCde.top.define "square" (Kernel.square CCde.top)).run
  CCde.ppModule (do
    let _ ← CCde.top.define "square" <| CCde.top.argBase (k := .u64) "x" fun x =>
      CCde.top.procBody (CCde.top.ret x)
    CCde.top.define "caller" (Kernel.squarePlusOne CCde.top square))

#guard !foreignCaller.isOk
#guard !(CCde.ppProc "return" (Kernel.square CCde.top)).isOk
#guard !(CCde.ppProc "PTRDIFF_MAX" (Kernel.square CCde.top)).isOk

private abbrev Mixed : List CdeTop.Param := [.base .i16, .array .u64, .base .f32, .array .u64]

/-- Forward two independent array bounds, a signed scalar, and a floating-point scalar.
The exported names deliberately coincide with the printer's usual local names. -/
private def mixed (C : CdeTop) : C.Module (CdeTop.Ref C Mixed .u64) := do
  let square ← C.define "x" (Kernel.square C)
  let sum ← C.define "acc" (Kernel.sumOfSquares C square)
  let bias ← C.define "bias" (C.procBody (C.ret (C.lit (k := .u64) 3)))
  let combine ← C.define "combine" <|
    C.argBase "x" fun offset => C.argArray "n" fun left =>
      C.argBase "gain" fun gain => C.argArray "acc" fun right =>
        C.procBody <| cde {
          return sum left - sum right + C.cast .u64 offset + C.cast .u64 gain + bias.invoke (σ := Unit)
        }
  C.define "forward" <|
    C.argBase "offset" fun offset => C.argArray "left" fun left =>
      C.argBase "gain" fun gain => C.argArray "right" fun right =>
        C.procBody (C.ret (combine offset left gain right))

#guard ((Semantics.runModule mixed).toOption.bind fun f =>
  (f.symbol 7 #[2, 3] 2 #[3]).toOption) == some 16

-- An inline local array can be passed by address and takes its extent from its object type.
private def fromLocal (C : CdeTop) : C.Module (CdeTop.Ref C [] .u64) := do
  let square ← C.define "square" (Kernel.square C)
  let sum ← C.define "sum_of_squares" (Kernel.sumOfSquares C square)
  C.define "from_local" <| C.procBody <|
    C.newArray (.array fun i : Fin 2 => .value (C.lit (k := .u64) (i.val.toUInt64 + 2))) fun p =>
      C.ret (sum (C.load p))

example : ((Semantics.runModule fromLocal).map (·.symbol ())) = .ok (.ok 13) := by rfl'

/-- A call must evaluate an argument even when the callee discards its value. -/
private def checkedCall (C : CdeTop) : C.Module (CdeTop.Ref C [.array .u64] .u64) := do
  let ignoreArg ← C.define "ignore_arg" <| C.argBase (k := .u64) "x" fun _ =>
    C.procBody (C.ret (C.lit (k := .u64) 0))
  C.define "checked_call" <| C.argArray "xs" fun xs =>
    C.procBody (C.ret (ignoreArg (C.getAtIndex xs (C.index 0))))

example : ((Semantics.runModule checkedCall).map (·.symbol #[])) = .ok (.error .outOfBounds) := by
  rfl'

/-- The kernel may export EOF and main. Its parameter hint also names a stdint.h macro. -/
private def hostedMain (C : CdeTop) : C.Module (CdeTop.Ref C [] .i32) := do
  let echo ← C.define "EOF" <| C.argBase (k := .i32) "PTRDIFF_MAX" fun x =>
    C.procBody (C.ret x)
  C.define "main" (C.procBody (C.ret (echo (C.lit (-513)))))

/-- The callee observes its own slots, including when a caller swaps two different lengths. -/
private def swappedDimensions (C : CdeTop) : C.Module (CdeTop.Ref C [.array .u8, .array .u8] .u64) := do
  let shape ← C.define "shape" <|
    C.argArray (k := .u8) "xs" fun {n} _ => C.argBase (k := .u32) "padding" fun _ =>
      C.argArray (k := .u8) "ys" fun {m} _ =>
        C.procBody <| if n == .param 0 && m == .param 1 then
          C.withAccumulator (C.lit (k := .u64) 0) fun acc =>
            C.seq (C.forFin (.param 0) fun _ => C.addAssign acc (C.lit 100))
              (C.forFin (.param 1) fun _ => C.addAssign acc (C.lit 1))
        else C.ret (C.lit 0xffffffffffffffff)
  C.define "swapped_dimensions" <|
    C.argArray "first" fun xs => C.argArray "second" fun ys =>
      C.procBody (C.ret (shape ys (C.lit 0) xs))

example : ((Semantics.runModule swappedDimensions).map (fun f => f.symbol #[0, 0, 0] #[0])) =
    .ok (.ok 103) := by rfl'

def check (dir : System.FilePath) (mode : CCall.CompilerMode) (config : Configuration) : IO Nat := do
  let entry ← CCall.compileModule dir mode (hostedMain CCde.top)
  unless (← entry.invokeMany #[()]) == #[-513] do
    throw (IO.userError "The compiled main procedure returned the wrong scalar")
  let checked ← CCall.compileModule dir mode (checkedCall CCde.top)
  checkRejected checked (CCall.encodeProc [.array .u64]) "empty-call-argument" #[]
  let program := procedures CCde.top
  let scalars := #[0, 3, 0xffffffffffffffff]
  let sq ← checkEntry dir mode config "square" (Exports.square <$> program) Spec.square id scalars
  let plus ← checkEntry dir mode config "square_plus_one" (Exports.squarePlusOne <$> program)
    Spec.squarePlusOne id scalars
  let sum ← checkEntry dir mode config "sum_of_squares" (Exports.sumOfSquares <$> program)
    Spec.sumOfSquares List.toArray #[[], [1, 2, 3], [0xffffffffffffffff, 1]]
  let localArray ← checkEntry dir mode { config with numTests := 0 } "from_local" (fromLocal CCde.top)
    (fun () => 13) id #[()]
  let slots ← checkEntry dir mode config "swapped_dimensions" (swappedDimensions CCde.top)
    (fun (xs, ys) => 100 * ys.length.toUInt64 + xs.length.toUInt64)
    (fun (xs, ys) => (xs.toArray, ys.toArray))
    (#[(List.replicate 3 0, [0]), ([4, 5], []), ([], [1, 2]), ([], [])] :
      Array (List UInt8 × List UInt8))
  -- Generate ordinary integer gains with an exact binary32 representation.
  let _ : Plausible.Arbitrary Int16 := ⟨UInt16.toInt16 <$> Plausible.Arbitrary.arbitrary⟩
  let _ : Plausible.Shrinkable Int16 := ⟨fun x =>
    Plausible.Shrinkable.shrink x.toUInt16 |>.map UInt16.toInt16⟩
  let mixedCases ← checkEntry dir mode config "forward" (mixed CCde.top)
    (fun (offset, left, gain, right_) =>
      Spec.sumOfSquares left - Spec.sumOfSquares right_ + offset.toInt64.toUInt64 + gain.toUInt64 + 3)
    (fun (offset, left, gain, right_) =>
      (offset, left.toArray, gain.toUInt32.toFloat32, right_.toArray))
    (#[(0, [], 0, []), (-3, [2, 3], 5, []), (7, [], 2, [0xffffffffffffffff])]
      : Array (Int16 × List UInt64 × UInt8 × List UInt64))
  return sq + plus + sum + localArray + slots + mixedCases

end LeanGenTests.Procedures
