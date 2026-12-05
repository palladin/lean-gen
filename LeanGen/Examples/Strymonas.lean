import LeanGen.CCde
import LeanGen.Examples.Strymonas.AmRadio.Spec
import LeanGen.Examples.Strymonas.Benchmarks.Correctness
import LeanGen.Examples.Strymonas.Correctness
import LeanGen.Examples.Strymonas.GnuRadioFm.Spec
import LeanGen.Examples.Strymonas.SlidingWindow.Spec
import LeanGen.Examples.Strymonas.StreamItFm.Spec

/-! Runnable examples used by both the C emitter and the compiled-C/spec tests. -/

set_option autoImplicit false

namespace LeanGen.Examples.Strymonas

structure Example (Input : Type) where
  name : String
  spec : Input → UInt32
  program : CCde.backend.Stm Unit UInt32

def arrayExamples : Array (Example (List UInt32)) :=
  let B := CCde.backend
  #[⟨"sum_squares", Benchmarks.Spec.sumOfSquares, Benchmarks.Kernel.sumOfSquares B CCde.input⟩,
    ⟨"sum", Benchmarks.Spec.sum, Benchmarks.Kernel.sum B CCde.input⟩,
    ⟨"sum_squares_even", Benchmarks.Spec.sumOfSquaresEven, Benchmarks.Kernel.sumOfSquaresEven B CCde.input⟩,
    ⟨"maps", Benchmarks.Spec.maps, Benchmarks.Kernel.maps B CCde.input⟩,
    ⟨"filters", Benchmarks.Spec.filters, Benchmarks.Kernel.filters B CCde.input⟩]

def closedExamples : Array (Example Unit) := #[
  ⟨"ex2", fun _ => Spec.ex2, Kernel.ex2 CCde.backend⟩,
  ⟨"same_st", fun _ => Spec.sameSt, Kernel.sameSt CCde.backend⟩]

def kernels : Array (String × CCde.backend.Stm Unit UInt32) :=
  let arrays := arrayExamples |>.map fun e => (e.name, e.program)
  let closed := closedExamples |>.map fun e => (e.name, e.program)
  arrays ++ closed

end LeanGen.Examples.Strymonas
