import LeanGen.VerifiedCCde.Examples
import LeanGenTests.Effects.External
import LeanGenTests.Fixtures.Memory.Kernel
import LeanGenTests.Fixtures.Procedures.Kernel

/-! A batched Linux test entry point generated with the same checked AST pipeline.
The caller supplies lengths and raw words. Neither expected results nor comparisons
are part of the compiled program. -/

set_option autoImplicit false

namespace LeanGenTests.VerifiedC
open LeanGen LeanGen.VerifiedCCde LeanCFrontend.Ast

def capacity := 128

private def getWord : Build Expr := do
  let ty := FunType.mk flag [] false true
  requireFunction "getchar" ty
  let x ← declare word #[.store #[] (literal 0)]
  counted (pure (literal 0)) (pure (literal 16)) fun _ => do
    let ch ← snapshot (callExpr "getchar" ty #[])
    let digit := arith .sub ch (literal 65)
    ensure (cmp .lt digit (literal 16))
    emit (assign x (arith .bitOr (arith .shl (read x) (literal 4)) digit))
  return read x

private def putWord (x : Expr) : Build Unit := do
  let ty := FunType.mk flag [flag] false true
  requireFunction "putchar" ty
  let v ← snapshot (cast word x)
  counted (pure (literal 0)) (pure (literal 16)) fun i => do
    let shift := arith .mul (literal 4) i
    let digit := arith .bitAnd (arith .shr v shift) (literal 15)
    emit (.expr (callExpr "putchar" ty #[cast flag (arith .add digit (literal 65))]))

private def getArray : Build (Expr × Expr) := do
  let n ← getWord
  ensure (cmp .le n (literal capacity))
  let t := scalar .u32
  let buf ← declare (qual (.array t (.fixed capacity))) #[] true
  let p := value (ptr t) (.conv .arrayDecay buf false false)
  counted (pure (literal 0)) (pure n) fun i => do
    let x ← getWord
    emit (assign (← ofExcept (deref (← element p i))) (cast t x))
  return (n, p)

private def invoke (name : String) (args : Array Expr) (result := word) : Build Unit := do
  let ty := FunType.mk result (args.toList.map (·.ty)) false true
  let x ← snapshot (callExpr name ty args)
  putWord x

private def lowBytes (n p : Expr) : Build Unit :=
  counted (pure (literal 0)) (pure n) fun i => do
    let cell ← ofExcept (deref (← element p i))
    emit (assign cell (cast cell.ty (arith .bitAnd (read cell) (literal 255))))

-- The test host is compiled separately from the kernel. A draw consumes one
-- input word and emits a marker outside the UInt32 range. Both operations
-- use the same UInt32 conversion as Effects.External.handler.
private def service (op : LeanGenTests.Effects.External.Op) : Function :=
  ⟨LeanGenTests.Effects.External.sig.name op, .u64, do
    let x ← parameter word
    let y ← parameter word
    let z ← parameter word
    ensure (cmp .eq y (literal 0))
    ensure (cmp .eq z (literal 0))
    let asUInt32 := fun x => cast word (cast (scalar .u32) x)
    match op with
    | .draw =>
      ensure (cmp .eq x (literal 0))
      let reply ← getWord
      putWord (literal LeanGenTests.Effects.External.drawMarker.toNat)
      emit (.ret (some (asUInt32 reply)))
    | .print =>
      putWord (asUInt32 x)
      emit (.ret (some (literal 0)))⟩

private def runEffects : Build Unit := do
  let t := scalar .u32
  let seed := cast t (← getWord)
  let buf ← declare (qual (.array t (.fixed 2))) #[] true
  let p := value (ptr t) (.conv .arrayDecay buf false false)
  let first ← ofExcept (deref (← element p (literal 0)))
  let second ← ofExcept (deref (← element p (literal 1)))
  emit (assign first (cast t (literal 0)))
  emit (assign second (cast t (literal 0xffffffff)))
  invoke "draw_and_sum" #[seed, literal 2, p]
  putWord (read first)
  putWord (read second)
  requireFunction "draw_print_sum" (FunType.mk word [] false true)
  invoke "draw_print_sum" #[]
  requireFunction "print_until_zero" (FunType.mk word [word] false true)
  invoke "print_until_zero" #[← getWord]

private def runCase : Build Unit := do
  let (n, xs) ← getArray
  let (m, ys) ← getArray
  for name in #["sum_squares", "sum", "sum_squares_even"] do
    invoke name #[n, xs]
  for e in Examples.Strymonas.wordPairs do invoke e.name #[n, xs, m, ys]
  invoke "point_norm" #[cast (scalar .u32) n, cast (scalar .u32) m] (scalar .u32)
  lowBytes m ys
  -- The codec receives byte values widened to separate 32-bit cells.
  invoke "square_in_place" #[n, xs]
  counted (pure (literal 0)) (pure n) fun i => do
    putWord (read (← ofExcept (deref (← element xs i))))
  lowBytes n xs
  invoke "decoding" #[n, xs, m, ys]
  runEffects

private def entry : Build Unit := do
  let count ← getWord
  counted (pure (literal 0)) (pure count) fun _ => runCase
  emit (.ret (some (boolean false)))

def testProgram : Except String Checked := do
  let point ← procedure (ps := [.base .u32, .base .u32]) (r := .u32) (w := none) "point_norm"
    (top.argBase "x" fun x => top.argBase "y" fun y =>
      top.procBody (Fixtures.Memory.Kernel.pointNorm top x y))
  let squares ← procedure "square_in_place" (Fixtures.Memory.Kernel.squareInPlace.proc top)
  let effects ← procedure "draw_and_sum" (LeanGenTests.Effects.Kernel.proc top)
  let p ← translate ((← benchmarkFunctions) ++ #[point, squares, effects, service .draw, service .print])
  check (← addEntry p "main" flag entry)

end LeanGenTests.VerifiedC
