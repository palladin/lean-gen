import LeanGen.VerifiedCCde.Examples
import LeanGen.VerifiedCCde.Viewer
import LeanGenTests.Fixtures.Procedures.Kernel
import LeanGenTests.Fixtures.SumOfSquares.Kernel
import LeanGenTests.VerifiedC.Conversions

/-! Generate typed C adapters for the Lean array tests. In a 64-bit Lean ByteArray
the header takes three words. The harness stores an element count in the next word. -/

set_option autoImplicit false

namespace LeanGenTests.VerifiedC
open LeanGen LeanGen.VerifiedCCde LeanCFrontend.Ast

private def count (buf : Expr) : Build Expr := do
  ofExcept (deref (← element buf (literal 3)))

private def args (buf : Expr) (ty : QualType) : Build (Array Expr) := do
  let data ← element buf (literal 4)
  let p := if ty.same data.ty then data else value ty (.conv .pointerToPointer data true false)
  return #[read (← count buf), p]

private def adapter (f : FunctionDecl) : Build Unit := do
  let x ← parameter (ptr word)
  let y ← parameter (ptr word)
  let out ← parameter (ptr word)
  let mut argv := #[]
  match f.type.params with
  | [_, a, _, b] => argv := (← args x a) ++ (← args out b)
  | [_, a, _, b, _, c] => argv := (← args x a) ++ (← args y b) ++ (← args out c)
  | _ => throw s!"Unexpected buffer signature for {f.name}"
  let n ← snapshot (callExpr f.name f.type argv)
  emit (assign (← count out) n)
  emit (.ret (some out))

private def inlineMatrix : CdeTop.Kernel [.base .u64] .u64 := .of fun C =>
  C.argBase "base" fun x =>
    C.procBody (Fixtures.Memory.Kernel.inlineAt C
      (fun r c => C.add x (C.lit (10 * (r.val + 1) + c.val).toUInt64)) (C.fin 1) (C.fin 2))

private def wordPair (name : String) (k : Cde.Scalar)
    (op : (C : Cde) → C.Exp .empty (.scalar k) → C.Exp .empty (.scalar k) →
      C.Exp .empty (.scalar k)) : Except String Function :=
  procedure (ps := [.base k, .base k]) (r := k) (w := none) name
    (top.argBase "x" fun x => top.argBase "y" fun y => top.procBody (top.ret (op top x y)))

/-- The last test must short-circuit before the failing check. The body check
also turns a stale guard into a deterministic failure instead of an infinite loop. -/
private def guarded : CdeTop.Kernel [.base .u64] .u64 := .of fun C =>
  C.argBase "x" fun x => C.procBody <|
    C.withLocal (C.lit (k := .u64) 0) fun i =>
      let limit := C.logAnd (C.weaken x) (C.lit 7)
      let below := C.lt (C.dref i) limit
      let test := C.and below (C.check below (C.bool true))
      let next := C.assign i (C.check below (C.add (C.dref i) (C.lit 1)))
      C.seq (C.while_ test next) (C.ret (C.dref i))

private def reduction (name : String) : Build Unit := do
  let buf ← parameter (ptr word)
  let ty := FunType.mk word [word, ptr word] false true
  let value ← snapshot (callExpr name ty (← args buf (ptr word)))
  emit (.ret (some value))

/-- Exercise the Cde cast for each type pair using raw input and output bits. -/
private def conversion : Build Unit := do
  let pair ← parameter word
  let input ← parameter word
  for (src, dst) in conversions, i in [:conversions.size] do
    let x : Exp .empty (.scalar src) := ⟨pure (cast (scalar src) input)⟩
    branch (cmp .eq pair (literal i)) (do
      let value ← (backend.cast dst x).run
      emit (.ret (some (cast word value)))) (pure ())
  ensure (boolean false)
  emit (.ret (some (literal 0)))

private def fixtures : Except String (Array Function) := do
  return #[
    kernel "inline_matrix" inlineMatrix,
    kernel "test_guard" guarded,
    kernel "direct_sum" Fixtures.SumOfSquares.Kernel.sumOfSquaresProc,
    kernel "particle_moment" Fixtures.Memory.Kernel.particleMomentProc,
    ← wordPair "test_div" .i64 (fun C => C.div),
    ← wordPair "test_rem" .i64 (fun C => C.mod),
    ← wordPair "test_rem32" .f32 (fun C => C.rem),
    ← wordPair "test_rem64" .f64 (fun C => C.rem),
    ← wordPair "test_shl" .u64 (fun C => C.shiftLeft),
    ← wordPair "test_shr" .u64 (fun C => C.shiftRight),
    ← wordPair "test_sar" .i64 (fun C => C.shiftRight)]

def nativeFixtures : Except String Checked := do
  let module ← compileModule (Fixtures.Procedures.procedures top)
  let data ← ((← rleFunctions) ++ (← radioFunctions)).foldlM addFunction module.ast
  let mut unit := data
  for f in data.functions.extract module.ast.functions.size data.functions.size do
    if f.body.isSome then
      unit ← addEntry unit ("test_" ++ f.name) (ptr word) (adapter f)
  unit ← ((← fractalFunctions) ++ (← fixtures)).foldlM addFunction unit
  unit ← addEntry unit "test_conversion" word conversion
  unit ← addEntry unit "test_mandelbrot_frame" (ptr (scalar .u32)) (frameWrapper "mandelbrot_frame")
  for name in #["direct_sum", "sum_of_squares"] do
    unit ← addEntry unit ("test_" ++ name) word (reduction name)
  check unit

end LeanGenTests.VerifiedC

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "Expected the destination assembly path")
  let p ← IO.ofExcept LeanGenTests.VerifiedC.nativeFixtures
  IO.FS.writeFile path (← IO.ofExcept p.assembly)
