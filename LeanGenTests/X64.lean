import LeanGenX64
import LeanGen.Examples.Mandelbrot.Correctness
import LeanGenTests.Fixtures.SumOfSquares.Correctness
import LeanGenTests.Fixtures.Memory.Correctness
import LeanGenTests.Fixtures.Procedures.Correctness

/-! Test the x86-64 compiler theorems against the shared kernel specifications.
Lake checks this module separately because the two Kraken models use overlapping names. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

open LeanGen

-- A collision introduced only after expansion or by the runner must be rejected.
#guard (X64.prepare #[.udiv, .label ".L_lean_gen_div_0_done"]).isOk == false
#guard (X64.prepare #[.label ".L_stop", .ret]).isOk == false

-- Validate the actual two-entry frame layout, including the reserved
-- arithmetic entry, even on a host that only runs AArch64 object code.
open LeanGen.Examples.Mandelbrot in
#guard (do
  let pair ← Viewer.entries X64.generator
  X64.Module.checkWithImports #[pair.1, pair.2] #[(Optimized.sample X64.generator).function]
  X64.CodeLayout.check (X86.code pair) : Except String Unit).isOk

namespace LeanGenTests.Fixtures
open LeanGen.X64

private theorem succeeds {α : Type} {result : Except String α}
    (h : result.isOk) : ∃ value, result = .ok value := by
  cases result with
  | ok x => exact ⟨x, rfl⟩
  | error msg => contradiction

open LeanGen.Examples.Mandelbrot in
example {program : Program}
    (compiled : X64Cde.kernelProgram "mandelbrot" Kernel.escapeProc = .ok program) :
    Preservation.Agrees (ps := [.base .f32, .base .f32, .base .u32]) (r := .u32)
      "mandelbrot" program (fun (x,y,n) => .ok (Spec.escape x y n)) :=
  compileKernel_spec Kernel.escapeProc (fun (x,y,n) => Spec.escape x y n) compiled
    (fun (x,y,n) => escape_correct x y n)

namespace SumOfSquares.X64Proof

/-- The standalone array loop computes the list sum of squares. -/
theorem sumOfSquares_machine_spec :
    ∃ program, X64Cde.kernelProgram "sum_squares_u64" Kernel.sumOfSquaresProc = .ok program ∧
      Preservation.Agrees (ps := [.array .u64]) (r := .u64) "sum_squares_u64" program
        (fun xs => .ok (Spec.sumOfSquares xs.toList)) := by
  obtain ⟨program, compiled⟩ := succeeds
    (result := X64Cde.kernelProgram "sum_squares_u64" Kernel.sumOfSquaresProc) (by rfl')
  exact ⟨program, compiled, compileKernel_spec Kernel.sumOfSquaresProc
    (fun xs => Spec.sumOfSquares xs.toList) compiled sumOfSquaresProc_correct⟩

end SumOfSquares.X64Proof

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

end Procedures.X64Proof

end LeanGenTests.Fixtures
