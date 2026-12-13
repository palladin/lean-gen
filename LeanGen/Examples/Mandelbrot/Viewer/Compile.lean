import LeanGen.Examples.Mandelbrot.Support.Native
import LeanGen.Kraken.Target

/-! The two viewer entries, in selector order. The model reserves a separate
non-executable word for the imported arithmetic routine. Only the two kernel
bodies go to the assembler. -/

set_option autoImplicit false

namespace LeanGen.Examples.Mandelbrot.Viewer

def code (pair : AArch64.Function × AArch64.Function) : Program :=
  pair.1.code ++ pair.2.code ++ [.label Optimized.symbol, AArch64.boundaryWord]

def compile : (target : NativeTarget) →
    Except String (Native.Function target.compiler.D × Native.Function target.compiler.D)
  | .aarch64 => do
    let pair ← entries AArch64.generator
    AArch64.CodeLayout.verify code pair
  | .x86_64 => entries X64.generator

end LeanGen.Examples.Mandelbrot.Viewer
