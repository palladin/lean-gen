import LeanGen.VerifiedCCde.ModuleCorrectness
import LeanGenTests.Fixtures.Procedures.Correctness

/-! The compiled loop calls a separate squaring function on each element. -/

set_option autoImplicit false

namespace LeanGenTests.Fixtures.Procedures
open LeanGen LeanGen.VerifiedCCde

set_option maxHeartbeats 6000000 in
theorem linked_sumOfSquares :
    ∃ u, compileModule (procedures top) = .ok u ∧
      Preservation.ModuleAgrees u "sum_of_squares" [.array .u64] .u64
        (fun xs => .ok (Spec.sumOfSquares xs.toList)) := by
  have success : (compileModule (procedures top)).isOk = true := by decide +kernel
  cases h : compileModule (procedures top) with
  | error err => rw [h] at success; contradiction
  | ok u =>
    refine ⟨u,rfl,compileModule_spec procedureModule (p := sumDecl) (.there .here)
      (selectExports top) h (fun xs => Spec.sumOfSquares xs.toList) ?_⟩
    intro xs
    change Array UInt64 at xs
    obtain ⟨ys,rfl⟩ : ∃ ys : List UInt64, ys.toArray = xs := ⟨xs.toList,by simp⟩
    rw [List.toList_toArray]
    with_unfolding_all exact sumOfSquares_correct ys

end LeanGenTests.Fixtures.Procedures
