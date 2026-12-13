import LeanGen.Examples.Mandelbrot.Correctness
import LeanGen.Kraken.Compiler

/-! The Mandelbrot example compiles both the point query and the full frame renderer. -/

set_option autoImplicit false

namespace LeanGen.Examples.Mandelbrot

def compileModule (g : Native.Generator) : Except String (Native.Module g.D) := do
  let points ← g.compileKernel "mandelbrot" Kernel.escapeProc
  let frame ← g.compileProc "mandelbrot_frame" (Kernel.frameProc g.top)
  g.verify id (points.push frame)

end LeanGen.Examples.Mandelbrot
