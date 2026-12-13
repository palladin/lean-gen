import LeanGen.Examples.Mandelbrot.Kernel
import LeanGen.Kraken.Compiler

/-! Compile both Cde frames for the selected target. The optimized frame calls
`mandelbrot_sample`, which is exported by `Support/Numeric.lean`. -/

set_option autoImplicit false

namespace LeanGen.Examples.Mandelbrot.Optimized

def symbol := "mandelbrot_sample"

/-- An imported symbol has a signature and contributes no instructions. -/
def sample (g : Native.Generator) : g.target.Symbol params .u64 :=
  ⟨{name := symbol, code := [], signature :=
    ⟨#[.scalar .f64, .scalar .f64, .scalar .f64, .scalar .f64, .scalar .f64, .scalar .u64],
      .scalar .u64⟩}⟩

def procedure (g : Native.Generator) : g.target.Proc [.base .f64] .u64 (some .u32) :=
  g.target.argBase "phase" fun phase =>
    g.target.argArray .write "pixels" fun out =>
      frame g.target (sample g) (g.target.weaken phase) out

def compile (g : Native.Generator) (name : String) : Except String (Native.Function g.D) :=
  g.function name (.scalar .u64) (procedure g).run

end LeanGen.Examples.Mandelbrot.Optimized

namespace LeanGen.Examples.Mandelbrot.Viewer

/-- Put the live renderer first and the reference used in the equivalence proof second. -/
def entries (g : Native.Generator) :
    Except String (Native.Function g.D × Native.Function g.D) := do
  let fast ← Optimized.compile g "mandelbrot_native"
  let ref ← g.compileProc "mandelbrot_frame" (Kernel.frameProc g.top)
  return (fast, ref)

end LeanGen.Examples.Mandelbrot.Viewer
