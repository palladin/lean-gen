import LeanGen.AArch64Cde
import LeanGen.Semantics.Proc
import LeanGenTests.Fixtures.Procedures.Kernel
import LeanGenTests.Fixtures.Procedures.Spec

/-! Translation validation for the two exports of the existing squareProcedures module.
The proof uses the symbolic execution pattern from Kraken's AArch64 call example
(`Kraken/AArch64/Examples/CallConv/AAPCS64Inc.lean`) and ends before printing and assembly. -/

set_option autoImplicit false
set_option maxRecDepth 8192
namespace LeanGenTests.Fixtures.Procedures.KrakenProof
open LeanGen
open Kraken (WellFormedLayout)
open AArch64

/-- Materialize the instructions for symbolic execution. The kernel checks the resulting
term against the compiler independently of the elaborator. -/
def program : Program := by_elab
  match (AArch64Cde.compileModule (squareProcedures AArch64Cde.top)).map AArch64.Module.program with
  | .error msg => throwError msg
  | .ok p => return Lean.toExpr p

def generated : Except String Program :=
  (AArch64Cde.compileModule (squareProcedures AArch64Cde.top)).map AArch64.Module.program

theorem compiled : generated = .ok program := by rfl'

/-- Four-byte instructions give a valid layout for any base address. -/
abbrev layout (base : Int64) : WellFormedLayout program :=
  (CodeLayout.checked_map compiled AArch64Cde.compileModule_layout).code.layout base

/-- Both the final interpreter and the generated AArch64 exports implement the same
two ordinary Lean functions, including UInt64 wraparound. -/
theorem generated_correct :
    generated = .ok program ∧
    (∀ x : UInt64, (Semantics.runModule squareProcedures).map
      (fun f => (f.1.symbol x, f.2.symbol x)) =
        .ok (.ok (Spec.square x), .ok (Spec.squarePlusOne x))) ∧
    Implements program "square" Spec.square ∧
    Implements program "square_plus_one" Spec.squarePlusOne := by
  refine ⟨compiled, fun _ => by rfl', ?_, ?_⟩
  all_goals
    refine ⟨by decide, ?_⟩
    intro placement ra
    rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
    intro t hlr
    sym => kstep; tactic =>
    refine Eventually.done _ ⟨?_, ?_⟩
    · simp (config := { zetaDelta := true }) only [BitVec.extractLsb'_eq_self, hlr]
      exact Int64.toBitVec_inj.mp (by simp [Int64.ofInt])
    · simp (config := { zetaDelta := true }) only [BitVec.extractLsb'_eq_self]
      simp [Spec.squarePlusOne, Spec.square] <;> rfl

end LeanGenTests.Fixtures.Procedures.KrakenProof
