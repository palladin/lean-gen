import LeanGen.VerifiedCCde.Examples
import LeanGenTests.Effects.External
import LeanGenTests.Effects.Mixed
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

private def wordBuffer : Build Expr := do
  let t := scalar .u32
  let buf ← declare (qual (.array t (.fixed capacity))) #[] true
  return value (ptr t) (.conv .arrayDecay buf false false)

-- Preserve the original low bytes for decoding even after square_in_place mutates the words.
private def getArray : Build (Expr × Expr × Expr) := do
  let n ← getWord
  ensure (cmp .le n (literal capacity))
  let words ← wordBuffer
  let bytes ← wordBuffer
  counted (pure (literal 0)) (pure n) fun i => do
    let x ← getWord
    let store := fun (p v : Expr) => do
      emit (assign (← ofExcept (deref (← element p i))) (cast (scalar .u32) v))
    store words x
    store bytes (arith .bitAnd x (literal 255))
  return (n, words, bytes)

private def invoke (name : String) (args : Array Expr) (result := word) : Build Unit := do
  let ty := FunType.mk result (args.toList.map (·.ty)) false true
  let x ← snapshot (callExpr name ty args)
  putWord x

-- The host is compiled separately from the kernel. Only the test pipe
-- uses whole words. The imports have their own argument and result types.
private def draw : Build Unit := do
  let reply ← getWord
  putWord (literal LeanGenTests.Effects.External.drawMarker.toNat)
  emit (.ret (some (cast (scalar .u32) reply)))

private def printInt : Build Unit := do
  putWord (← parameter (scalar .u32))
  emit (.ret none)

private def update : Build Unit := do
  let x ← parameter word
  let i ← parameter word
  let bias ← parameter (scalar .i16)
  let delta ← parameter (scalar .u8)
  let adjust := arith .add (signExtend .i16 bias) delta
  emit (.ret (some (arith .add (arith .add x i) adjust)))

private def echo : Build Unit := do
  let x ← parameter (scalar .f64)
  emit (.ret (some x))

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
  requireFunction "update_twice" (FunType.mk word [word] false true)
  invoke "update_twice" #[cast word seed]
  -- Use the random seed for the low mantissa bits of a negative binary64 value.
  requireFunction "echo_float" (FunType.mk word [word] false true)
  invoke "echo_float" #[arith .bitOr (literal 0xbff0000000000000) seed]

private def runCase : Build Unit := do
  let (n, xs, leftBytes) ← getArray
  let (m, ys, rightBytes) ← getArray
  for name in #["sum_squares", "sum", "sum_squares_even"] do
    invoke name #[n, xs]
  for e in Examples.Strymonas.wordPairs do invoke e.name #[n, xs, m, ys]
  invoke "point_norm" #[cast (scalar .u32) n, cast (scalar .u32) m] (scalar .u32)
  invoke "square_in_place" #[n, xs]
  counted (pure (literal 0)) (pure n) fun i => do
    putWord (read (← ofExcept (deref (← element xs i))))
  invoke "decoding" #[n, leftBytes, m, rightBytes]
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
  let p ← translate ((← benchmarkFunctions) ++ #[point, squares, effects])
  let sig := LeanGenTests.Effects.External.sig
  let p ← addEntry p (sig.name .draw) (scalar .u32) draw
  let p ← addEntry p (sig.name .printInt) (qual .void) printInt
  let mixed := LeanGenTests.Effects.Mixed.sig
  let p ← addEntry p (mixed.name .update) word update
  let p ← addEntry p (mixed.name .echo) (scalar .f64) echo
  check (← addEntry p "main" flag entry)

end LeanGenTests.VerifiedC
