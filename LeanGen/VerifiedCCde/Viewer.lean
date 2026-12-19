import LeanGen.VerifiedCCde.Compiler
import LeanGen.Examples.Mandelbrot.Kernel

/-! The Linux viewer links the optimized Cde renderer and the Lean arithmetic helper.
Only the wrapper knows the layout of the Lean byte array. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde
open LeanCFrontend.Ast Examples.Mandelbrot

def renderer : target.Proc [.base .f64] .u64 (some .u32) :=
  target.argBase "phase" fun phase =>
    target.argArray .write "pixels" fun output =>
      Optimized.frame target (.imported "mandelbrot_sample") (target.weaken phase) output

def frameKernel : Function := ⟨"mandelbrot_native", .u64, renderer.run⟩

private def wrapper : Build Unit := do
  let phase ← parameter word
  let buf ← parameter (ptr (scalar .u32))
  -- On LP64 lean_sarray_object has three 8-byte words before the pixel data.
  let pixels ← element buf (literal 6)
  let n := literal (width * height)
  let ty := FunType.mk word [word, word, pixels.ty] false true
  let count ← snapshot (callExpr frameKernel.name ty #[phase, n, pixels])
  ensure (cmp .eq count n)
  emit (.ret (some buf))

def viewer : Except String Checked := do
  let p ← translate #[frameKernel]
  check (← addEntry p "lean_gen_render" (ptr (scalar .u32)) wrapper)

end LeanGen.VerifiedCCde
