import LeanGenX64.Examples
import LeanGenX64.BinaryCorrectness
import LeanGenX64.ModuleCorrectness

/-! The x86-64 half of the two-procedure example. Use Kraken's System V
call contract and symbolic execution as in its SysVInc example. -/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace LeanGen

-- A collision introduced only after expansion or by the runner must be rejected.
#guard (X64.prepare #[.udiv, .label ".L_lean_gen_div_0_done"]).isOk == false
#guard (X64.prepare #[.label ".L_stop", .ret]).isOk == false

end LeanGen

namespace LeanGen.Examples.Procedures.X64Proof
open Kraken.X64.Stack

/-- A standalone instance of the general single-register theorem. -/
theorem square_compiles :
    ∃ p, X64Cde.kernelProgram "square" Kernel.square = .ok p ∧
      X64.Implements p "square" Spec.square :=
  X64.Leaf.compileKernel_spec Kernel.square "square" (by
    refine ⟨by rfl', ⟨"square", ⟨#[.scalar .u64], .scalar .u64⟩,
      [.label "square", .mul .arg0 .arg0, .ret], #[]⟩, by rfl', by rfl'⟩)
    Spec.square (fun _ => by rfl')

/-- The selected entry is correct even in the full module with its loop
and pointer-manipulating siblings. -/
theorem linked_squarePlusOne {p : Program}
    (compiled : X64Cde.compileProgram (procedures X64Cde.top) = .ok p) :
    X64.Implements p "square_plus_one" Spec.squarePlusOne := by
  apply X64.Leaf.compileModule_spec procedureModule (.there (.there .here))
    (selectExports X64Cde.top) Spec.squarePlusOne compiled
  · rfl'
  · intro x
    rfl'

def generated : Except String Program :=
  X64Cde.compileProgram (squareProcedures X64Cde.top)

def program : Program := by_elab
  match generated with
  | .error msg => throwError msg
  | .ok p => return Lean.toExpr p

/-- A concrete layout at any base address. IMUL and LEA occupy four bytes here,
MOV three, and RET one. Kraken assigns zero bytes to the two labels. -/
abbrev layout (base : Int64) : Kraken.WellFormedLayout program where
  start := base
  instrSize i := match i with
    | 1 | 5 | 6 => 4
    | 2 | 7 => 3
    | _ => 1
  instrSize_pos := by intro i; split <;> decide
  no_overflow := of_decide_eq_true (by rfl')
  unique_labels := by decide

#guard_msgs (drop info) in
/-- The selected square procedures return the specified modular UInt64 values
for every argument and restore the caller's stack and saved registers. -/
theorem generated_correct :
    generated = .ok program ∧
    (∀ x : UInt64, (Semantics.runModule squareProcedures).map
      (fun f => (f.1.symbol x, f.2.symbol x)) =
        .ok (.ok (Spec.square x), .ok (Spec.squarePlusOne x))) ∧
    X64.Implements program "square" Spec.square ∧
    X64.Implements program "square_plus_one" Spec.squarePlusOne := by
  refine ⟨by rfl', fun _ => by rfl', ?_, ?_⟩
  all_goals
    refine ⟨by decide, ?_⟩
    intro placement x R ra
    rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
    rintro t ⟨⟨-, hdf, hmem⟩, harg⟩
    sym => kstep; tactic =>
    refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
    · simp (config := { zetaDelta := true })
    · exact Owned.intro hmem (Int.toBytes_length _ _)
    · simp (config := { zetaDelta := true }) [harg, Spec.square, Spec.squarePlusOne]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_mul, BitVec.toNat_add, Nat.mod_add_mod]

end LeanGen.Examples.Procedures.X64Proof
