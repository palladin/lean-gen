import LeanGenTests.Fixtures.SumOfSquares.Correctness
import LeanGenTests.Fixtures.SumOfSquares.Simulation
import LeanGen.Kraken.RefinementExecution

/-! Compose the algorithm, compiler and machine refinement proofs. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace LeanGenTests.Fixtures.SumOfSquares.KrakenProof
open LeanGen LeanGen.AArch64

private def step (a x : UInt64) := a + x * x

private theorem source (xs : Array UInt64) :
    Semantics.evalKernel (Kernel.sumOfSquaresProc 0) xs = .ok (xs.toList.foldl step 0) := by
  rw [sumOfSquaresProc_correct, Spec.sumOfSquares, List.foldl_map]
  rfl

/-- Under the calling convention, the emitted program returns precisely the
direct interpreter's result for every input array that fits in memory. -/
theorem sumOfSquares_kernel_correct :
    ArrayKernelCorrect (Kernel.sumOfSquaresProc 0) "sum_squares_u64" 96 := by
  refine ⟨program, compiled, by decide, ?_⟩
  intro placement ra xs ptr rest fits
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? (k := 0) rfl]
  intro t ht
  let total := xs.toList.foldl step 0
  let I := fun i acc => (xs.toList.drop i).foldl step acc = total
  have advance : ∀ i acc, (hi : i < xs.size) → I i acc → I (i+1) (acc + xs[i] * xs[i]) := by
    intro i acc hi h
    unfold I at h
    rw [List.drop_eq_getElem_cons (by simpa using hi), Array.getElem_toList, List.foldl_cons] at h
    exact h
  have done : ∀ v, I xs.size v → v = total := by
    intro v h
    simpa only [I, List.drop_eq_nil_of_le (show xs.toList.length ≤ xs.size by simp),
      List.foldl_nil] using h
  rw [source]
  refine eventually_weaken _ _ _ _ ?_
    (reference_run xs ptr rest ra t fits ht I (· = total) rfl advance done)
  rintro s ⟨pc, ret, value⟩
  exact ⟨pc, congrArg Except.ok value.symm, ret⟩

/-- Composing compiler correctness with the source proof yields the ordinary
Lean specification at the machine return point. -/
theorem sumOfSquares_machine_spec :
    ArrayAgrees program "sum_squares_u64" 96
      (fun xs => .ok (Spec.sumOfSquares xs.toList)) := by
  obtain ⟨p, hp, agrees⟩ := sumOfSquares_kernel_correct
  rw [compiled] at hp
  cases hp
  rw [funext sumOfSquaresProc_correct] at agrees
  exact agrees

/-- The same module used to extract the reference instruction list. -/
def reference : AArch64.Module :=
  #[⟨"sum_squares_u64", ⟨#[.size, .ptr], .scalar .u64⟩, program, #[]⟩]

theorem compiled_module :
    AArch64Cde.compileKernel "sum_squares_u64" (Kernel.sumOfSquaresProc 0) = .ok reference := by
  rfl'

theorem reference_entry : Standalone reference "sum_squares_u64" :=
  ⟨by rfl', Array.any_eq_true.mpr ⟨0, by decide, rfl⟩, by rfl', by decide⟩

theorem optimized_entry : Standalone #[Optimized.function] "sum_squares_fast" :=
  ⟨Optimized.checked, Array.any_eq_true.mpr ⟨0, by decide, rfl⟩, by rfl', by decide⟩

/-- Compose the once-per-backend compiler proof with the per-program
simulation and the original Lean proof. Only the reference needs a stack.
The optimized procedure keeps the caller's complete memory intact. -/
theorem sumOfSquares_optimized_spec :
    ∃ budget, budget ≤ 32784 ∧ ∀ (xs : Array UInt64) (d : MachineData) (rest : DataMem),
      xs.size * 8 ≤ 2 ^ 64 → d.regs.X0 = xs.size.toUInt64 →
      Runner.Ready budget (inputWords xs d.regs.X1 rest) d →
      ∀ (e : MachineData) (mem : DataMem), e.regs.X0 = xs.size.toUInt64 →
        Runner.Ready 0 (inputWords xs e.regs.X1 mem) e →
        ∃ out, Finishes (Module.execute #[Optimized.function] "sum_squares_fast" e) (.ok out) ∧
          Runner.Restores 0 (inputWords xs e.regs.X1 mem) e out ∧
          out.regs.X0 = Spec.sumOfSquares xs.toList :=
  ArrayRefinement.compile_spec (fs := reference) (fast := #[Optimized.function])
    (bytes := 96) (optBytes := 0) (@sumOfSquares_optimization_correct) reference_entry optimized_entry
    (by decide) (Kernel.sumOfSquaresProc 0) compiled_module
    (fun xs => Spec.sumOfSquares xs.toList) sumOfSquaresProc_correct

end LeanGenTests.Fixtures.SumOfSquares.KrakenProof
