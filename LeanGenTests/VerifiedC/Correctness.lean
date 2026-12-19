import LeanGen.VerifiedCCde.Arithmetic
import LeanGenTests.Fixtures.Procedures.Kernel

/-! Composition checks for the verified C return-expression rules. -/

set_option autoImplicit false

namespace LeanGenTests.VerifiedC
open LeanGen LeanGen.VerifiedCCde LeanGen.VerifiedCCde.Arithmetic

theorem square_correct {u : Checked}
    (h : compileKernel "square" Fixtures.Procedures.Kernel.square = .ok u) :
    Agrees "square" Fixtures.Procedures.Kernel.square u :=
  Arithmetic.compileKernel_correct (.mul .input .input) rfl h

set_option maxHeartbeats 1500000 in
/-- The compiler success premise is discharged by the Lean kernel itself. -/
theorem square_compiles :
    ∃ u, compileKernel "square" Fixtures.Procedures.Kernel.square = .ok u ∧
      Agrees "square" Fixtures.Procedures.Kernel.square u := by
  have success : (compileKernel "square" Fixtures.Procedures.Kernel.square).isOk = true := by
    decide +kernel
  cases h : compileKernel "square" Fixtures.Procedures.Kernel.square with
  | error _ => rw [h] at success; contradiction
  | ok u => exact ⟨u, rfl, square_correct h⟩

private def mixed : CdeTop.Kernel [.base .u64] .u64 := .of fun C =>
  C.argBase "x" fun x =>
    C.procBody (C.ret (C.logXor (C.add (C.mul x x) (C.lit 9)) (C.sub x (C.lit 2))))

example {u : Checked} (h : compileKernel "mixed" mixed = .ok u) :
    Agrees "mixed" mixed u :=
  Arithmetic.compileKernel_correct
    (.bitXor (.add (.mul .input .input) (.constant 9)) (.sub .input (.constant 2))) rfl h

end LeanGenTests.VerifiedC
