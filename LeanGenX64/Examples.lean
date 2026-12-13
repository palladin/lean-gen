import LeanGenX64.ExecutePreservation
import LeanGen.Examples.Memory.Correctness
import LeanGen.Examples.Procedures.Correctness

/-! Compose the x86-64 compiler theorems with ordinary Lean specifications.
Each example also proves that the corresponding program compiles. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace LeanGen.Examples
open X64

private theorem succeeds {α : Type} {result : Except String α}
    (h : result.isOk) : ∃ value, result = .ok value := by
  cases result with
  | ok x => exact ⟨x, rfl⟩
  | error msg => contradiction

namespace Strymonas.Benchmarks.X64Proof

/-- The standalone array loop computes the list sum of squares. -/
theorem sumOfSquares_machine_spec :
    ∃ program, X64Cde.kernelProgram "sum_squares_u64" (Kernel.sumOfSquaresProc 0) = .ok program ∧
      Preservation.Agrees (ps := [.array .u64]) (r := .u64) "sum_squares_u64" program
        (fun xs => .ok (Spec.sumOfSquares xs.toList)) := by
  obtain ⟨program, compiled⟩ := succeeds
    (result := X64Cde.kernelProgram "sum_squares_u64" (Kernel.sumOfSquaresProc 0)) (by rfl')
  exact ⟨program, compiled, compileKernel_spec (Kernel.sumOfSquaresProc 0)
    (fun xs => Spec.sumOfSquares xs.toList) compiled sumOfSquaresProc_correct⟩

end Strymonas.Benchmarks.X64Proof

namespace Memory.X64Proof

/-- Both nested points share one record allocation. A write through an alias updates position. -/
theorem particleMoment_machine_spec :
    ∃ program, X64Cde.kernelProgram "particle_moment" Kernel.particleMomentProc = .ok program ∧
      Preservation.Agrees (ps := [.base .u32, .base .u32, .base .f32]) (r := .f32)
        "particle_moment" program (fun args => .ok (Spec.particleMoment args.1 args.2.1 args.2.2)) := by
  obtain ⟨program, compiled⟩ := succeeds
    (result := X64Cde.kernelProgram "particle_moment" Kernel.particleMomentProc) (by rfl')
  exact ⟨program, compiled, compileKernel_spec Kernel.particleMomentProc
    (fun args => Spec.particleMoment args.1 args.2.1 args.2.2) compiled particleMoment_correct⟩

/-- The caller gets the element count and the updated array in the original buffer. -/
theorem squareInPlace_machine_spec :
    ∃ program, X64Cde.mutArrayProgram "square_in_place" Kernel.squareInPlace = .ok program ∧
      MutArrayAgrees .u32 .u64 "square_in_place" program
        (fun xs => .ok ((Spec.squareInPlace xs).1.toUInt64, (Spec.squareInPlace xs).2)) := by
  obtain ⟨program, compiled⟩ := succeeds
    (result := X64Cde.mutArrayProgram "square_in_place" Kernel.squareInPlace) (by rfl')
  exact ⟨program, compiled, compileMutArray_spec Kernel.squareInPlace
    (fun xs => ((Spec.squareInPlace xs).1.toUInt64, (Spec.squareInPlace xs).2))
    compiled squareInPlace_correct⟩

end Memory.X64Proof

namespace Procedures.X64Proof

/-- The linked loop uses the earlier definition of square. -/
theorem linked_sumOfSquares :
    ∃ program, X64Cde.compileProgram (procedures X64Cde.top) = .ok program ∧
      ∃ bytes, bytes ≤ ProcedureScope.length * 32832 ∧ bytes % 16 = 0 ∧
        Preservation.ModuleAgrees program bytes "sum_of_squares" [.array .u64] .u64
          (fun xs => .ok (Spec.sumOfSquares xs.toList)) := by
  obtain ⟨program, compiled⟩ := succeeds
    (result := X64Cde.compileProgram (procedures X64Cde.top)) (by rfl')
  refine ⟨program, compiled, compileModule_spec procedureModule (p := sumDecl) (.there .here)
    (selectExports X64Cde.top) (fun xs => Spec.sumOfSquares xs.toList) compiled ?_⟩
  intro xs
  change Array UInt64 at xs
  obtain ⟨ys, rfl⟩ : ∃ ys : List UInt64, ys.toArray = xs := ⟨xs.toList, by simp⟩
  rw [List.toList_toArray]
  with_unfolding_all exact sumOfSquares_correct ys

end Procedures.X64Proof

end LeanGen.Examples
