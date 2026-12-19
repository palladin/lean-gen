import LeanGen.VerifiedCCde.CollectionCorrectness
import LeanGen.VerifiedCCde.Examples

/-! Check each exported example against the C semantics of its own
translation unit. The compiler theorem handles every input and outcome. -/

set_option autoImplicit false

namespace LeanGenTests.VerifiedC.Collections
open LeanGen LeanGen.VerifiedCCde LeanGen.Examples

set_option maxHeartbeats 6000000

theorem benchmarks_correct {u : Checked} (ok : benchmarks = .ok u) :
    ∀ e ∈ benchmarkExports, e.Agrees u := by
  refine compileCollection_correct ?_ ok
  simp [benchmarkExports, Strymonas.wordPairs, Strymonas.bytePairs, unary, pair, Export.valid]
  repeat' apply And.intro
  all_goals cde_derivation

theorem rle_correct {u : Checked} (ok : rle = .ok u) :
    ∀ e ∈ rleExports, e.Agrees u := by
  refine compileCollection_correct ?_ ok
  simp [rleExports, Export.valid]
  repeat' apply And.intro
  all_goals cde_writable

open SDR.SlidingWindow in
private theorem averages : CdeTop.BuiltWritable (fun C => Kernel.averagesProc C 3) := by
  simp only [CdeTop.BuiltWritable, Kernel.averagesProc, Kernel.averages, writeArray,
    show (3 : USize).toNat = 3 by simp, Kernel.windowSum]
  cde_writable

theorem radio_correct {u : Checked} (ok : radio = .ok u) :
    ∀ e ∈ radioExports, e.Agrees u := by
  refine compileCollection_correct ?_ ok
  simp [radioExports, Export.valid, averages]
  repeat' apply And.intro
  all_goals cde_writable

set_option maxRecDepth 8192 in
theorem fractal_correct {u : Checked} (ok : fractal = .ok u) :
    ∀ e ∈ fractalExports, e.Agrees u := by
  refine compileCollection_correct ?_ ok
  simp [fractalExports, Export.valid]
  exact ⟨Mandelbrot.Kernel.escapeProc.construction, by cde_writable⟩

end LeanGenTests.VerifiedC.Collections
