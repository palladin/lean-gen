import LeanGen.Kraken.Refinement
import LeanGenTests.Fixtures.SumOfSquares.Reference
import LeanGenTests.Fixtures.SumOfSquares.Optimized

/-! A direct simulation between two Kraken programs. The reference loop controls
the induction. The optimized loop consumes the same word at each iteration. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

namespace LeanGenTests.Fixtures.SumOfSquares
open LeanGen.AArch64
open Kraken (WellFormedLayout)
open Kraken.AArch64.AAPCS64
open Std.ExtHashMap

namespace Optimized

section Instructions
variable [WellFormedLayout program]

private def run (k : Nat) (r : Reg64s) (a : StatusFlags) (m : DataMem)
    (post : MachineState → Prop) : Prop :=
  Eventually (step1 program.toExecutable) post ⟨⟨r, a, m⟩, program.toExecutable.addrOf k⟩

variable {r : Reg64s} {a : StatusFlags} {m : DataMem} {post : MachineState → Prop}

private theorem init
    (next : run (if r.X0 = 0 then 8 else 3) {r with X2 := 0} a m post) :
    run 0 r a m post := by
  apply step_at (p := program) (k := 0) (d := .label "sum_squares_fast") rfl
  change run 1 r a m post
  apply step_at (p := program) (k := 1) (d := instr (.MOVZ .X2 0 .LSL0)) rfl
  simp only [instr, Directive.interp, Instr.interp, Kraken.Effects.All, Operation.interp,
    ConstExpr.interp!, MachineData.setRegOrZr]
  rw [show (BitVec.ofInt RegWidth.W64.bits (Int64.toInt 0) &&& 65535#RegWidth.W64.bits)
    <<< (MovShift.LSL0 (w := .W64)).toNat = 0#64 by decide]
  change run 2 {r with X2 := 0} a m post
  apply step_at (p := program) (k := 2) (d := instr (.CBZ .X0 (.label ".L_fast_done"))) rfl
  letI := program.toExecutable.labels
  have lab := Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf
    (p := program) (lbl := ".L_fast_done") (k := 8) rfl)
  have zero : (({r with X2 := 0} : Reg64s).getRegOrZr .X0 == 0) = decide (r.X0 = 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, Reaches.regZr]
    exact UInt64.toBitVec_inj
  by_cases eq : r.X0 = 0 <;>
    simp only [instr, Directive.interp, Instr.interp, Operation.interp, zero,
      eq, decide_false, Bool.false_eq_true, ↓reduceIte,
      ConstExpr.evalBranchTarget, ConstExpr.interp!, lab, Kraken.Effects.All] at next ⊢ <;> exact next

private theorem load (x : UInt64)
    (read : Mem.loadInt m r.X1.toBitVec 8 = some (Int.ofBytes x.toBytes))
    (next : run 5 {r with X1 := r.X1 + 8, X3 := x} a m post) :
    run 3 r a m post := by
  apply step_at (p := program) (k := 3) (d := .label ".L_fast_loop") rfl
  change run 4 r a m post
  let addr : AddrExpr := ⟨.X1, .imm ⟨8, some .Post⟩⟩
  apply step_at (p := program) (k := 4) (d := instr (.LDR .X3 (.addr addr))) rfl
  change Mem.loadInt m (r.getRegOrSp64 RegOrSp.X1.base) 8 = _ at read
  have val : BitVec.ofInt 64 (Int.ofBytes x.toBytes) = x.toBitVec :=
    congrArg UInt64.toBitVec (UInt64.ofBytes_toBytes x)
  simp only [instr, Directive.interp, Instr.interp, Operation.interp,
    AddrOrLit.interpLoad, AddrExpr.interpLoad]
  rw [Reaches.aligned (a := addr) (fun h => nomatch h)]
  simp only [addr, AddrExpr.eval, ConstExpr.interp!, Reaches.regSp, BitVec.signed,
    BitVec.ofInt_add, BitVec.ofInt_toInt, MachineData.load, Kraken.Effects.All_require_read_access,
    show (RegWidth.W64 : MemWidth).bytes = 8 from rfl, read, val,
    MachineData.setRegOrZr, Kraken.Effects.All]
  exact next

private theorem accumulate
    (next : run 6 {r with X2 := r.X2 + r.X3 * r.X3} a m post) :
    run 5 r a m post := by
  apply step_at (p := program) (k := 5) (d := instr (.MADD .X2 .X3 .X3 .X2)) rfl
  simp only [instr, Directive.interp, Instr.interp, Operation.interp, Reaches.regZr,
    MachineData.setRegOrZr, Kraken.Effects.All]
  rw [UInt64.add_comm] at next
  exact next

private theorem decrement
    (next : ∀ flags, run (if r.X0 - 1 = 0 then 8 else 3) {r with X0 := r.X0 - 1} flags m post) :
    run 6 r a m post := by
  apply step_at (p := program) (k := 6) (d := instr (.SUBS_e .X0 .X0 1)) rfl
  simp only [instr, Directive.interp, Instr.interp, Operation.interp, Reaches.regSp,
    ExtOrImmReg.interp, ConstExpr.interp!, MachineData.setRegOrZr, Kraken.Effects.All]
  change run 7 {r with X0 := r.X0 - 1}
    (StatusFlags.subs (r.X0 - 1).toBitVec r.X0.toBitVec 1#64) m post
  apply step_at (p := program) (k := 7) (d := instr (.B_cond .NE (.label ".L_fast_loop"))) rfl
  letI := program.toExecutable.labels
  have lab := Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf
    (p := program) (lbl := ".L_fast_loop") (k := 3) rfl)
  have zero : (StatusFlags.subs (r.X0 - 1).toBitVec r.X0.toBitVec 1#64).z =
      decide (r.X0 - 1 = 0) := by
    simp only [StatusFlags.subs, StatusFlags.from_result]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    exact UInt64.toBitVec_inj
  by_cases eq : r.X0 - 1 = 0 <;>
    simp only [instr, Directive.interp, Instr.interp, Operation.interp, CondCode.interp, zero,
      eq, decide_false, Bool.not_false, ↓reduceIte,
      ConstExpr.evalBranchTarget, ConstExpr.interp!, lab, Kraken.Effects.All] at next ⊢ <;>
    exact next _

private theorem finish (ra : Int64) (link : r.X30.toBitVec = ra.toBitVec)
    (done : post ⟨⟨{r with X0 := r.X2}, a, m⟩, ra⟩) :
    run 8 r a m post := by
  apply step_at (p := program) (k := 8) (d := .label ".L_fast_done") rfl
  change run 9 r a m post
  apply step_at (p := program) (k := 9) (d := instr (.ORR_s .X0 .XZR (shift .X2))) rfl
  simp only [instr, Directive.interp, Instr.interp, Operation.interp, shift,
    ShiftRegExpr.interp, show (Int64.toInt 0).toNat = 0 from rfl, BitVec.shiftLeft_zero,
    show r.getRegOrZr .XZR = 0#64 from rfl, BitVec.zero_or, Reaches.regZr, MachineData.setRegOrZr, Kraken.Effects.All]
  change run 10 {r with X0 := r.X2} a m post
  apply step_at (p := program) (k := 10) (d := instr (.RET .X30)) rfl
  simp only [instr, Directive.interp, Instr.interp, Operation.interp, Reaches.regZr, Kraken.Effects.All]
  change Eventually (step1 program.toExecutable) post
    ⟨⟨{r with X0 := r.X2}, a, m⟩, Int64.ofInt r.X30.toBitVec.toInt⟩
  rw [link, show Int64.ofInt ra.toBitVec.toInt = ra from Int64.ofInt_toInt ra]
  exact .done _ done

end Instructions

/-- At the matching loop head X0 is the number of unprocessed words, X1
points to the next word, and X2 contains the value of reference slot 2.
X3 and the condition flags can have any values. -/
private def head (xs : Array UInt64) (i : Nat) (acc value : UInt64) : Prop :=
  ∀ [WellFormedLayout program] (ptr : UInt64) (rest : DataMem) (ra : Int64) (t : MachineData),
    arrayCall xs ptr rest 0 ra t → ∀ tmp flags,
    run (if i < xs.size then 3 else 8)
      { t.regs with
        X0 := (xs.size - i).toUInt64
        X1 := .ofBitVec (wordAddr ptr.toBitVec i)
        X2 := acc
        X3 := tmp } flags t.dmem
      (fun s => s.pc = ra ∧ s.data.regs.X0 = value ∧
        Ret 0 (inputWords xs ptr rest) ra t s.data)

/-- The reference invariant carries the optimized execution up to the
corresponding loop head, for any eventual return value. -/
private def matchesHead (xs : Array UInt64) (i : Nat) (acc : UInt64) : Prop :=
  ∀ value, head xs i acc value → ArrayReturns program 0 xs value

private theorem left_zero {n i : Nat} (fits : n * 8 ≤ 2 ^ 64) :
    (n - i).toUInt64 = 0 ↔ ¬ i < n := by
  have bound : n - i < UInt64.size := by change n - i < 2 ^ 64; omega
  rw [← UInt64.toNat_inj, UInt64.toNat_ofNat_of_lt' bound, UInt64.toNat_zero]
  omega

private theorem start (xs : Array UInt64) (fits : xs.size * 8 ≤ 2 ^ 64) :
    matchesHead xs 0 0 := by
  intro value rest layout ptr mem ra t call
  have len := call.1
  have base := call.2.1
  have tail := rest ptr mem ra t call t.regs.X3 t.status
  change run 0 t.regs t.status t.dmem _
  apply init
  have z : t.regs.X0 = 0 ↔ ¬ 0 < xs.size := by
    rw [len]
    exact left_zero (i := 0) fits
  simp only [z, ite_not]
  rw [← base]
  simp only [Nat.sub_zero, wordAddr, Nat.zero_mul,
    BitVec.add_zero, ← len, ← base] at tail
  exact tail

private theorem advance (xs : Array UInt64) (fits : xs.size * 8 ≤ 2 ^ 64)
    (i : Nat) (acc : UInt64) (hi : i < xs.size) (before : matchesHead xs i acc) :
    matchesHead xs (i+1) (acc + xs[i] * xs[i]) := by
  intro value rest
  apply before value
  intro layout ptr mem ra t call tmp flags
  rw [ite_eq_left hi]
  have h := call.2.2.2.2
  rw [Kraken.Stack.Reserve, Kraken.Stack.Owned.zero, emp_sep] at h
  have read : Mem.loadInt t.dmem (wordAddr ptr.toBitVec i) 8 =
      some (Int.ofBytes xs[i].toBytes) := by
    unfold inputWords at h
    simpa [hi] using (cells_load_store hi h).1
  refine load xs[i] read (accumulate (decrement ?_))
  intro flags'
  have tail := rest ptr mem ra t call xs[i] flags'
  have ptrNext : wordAddr ptr.toBitVec (i+1) = wordAddr ptr.toBitVec i + 8#64 := by
    simp only [wordAddr, Nat.succ_mul, BitVec.ofNat_add, BitVec.add_assoc]
  have dec : (xs.size - i).toUInt64 - 1 = (xs.size - (i+1)).toUInt64 := by
    rw [← Nat.sub_sub]
    exact (UInt64.ofNat_sub (a := xs.size - i) (b := 1) (by omega)).symm
  rw [ptrNext] at tail
  simp only [dec, left_zero fits, ite_not]
  exact tail

private theorem complete (xs : Array UInt64) (acc : UInt64)
    (before : matchesHead xs xs.size acc) : ArrayReturns program 0 xs acc := by
  apply before
  intro layout ptr mem ra t call tmp flags
  rw [ite_eq_right (Nat.lt_irrefl _)]
  refine finish ra call.2.2.2.1 ?_
  exact ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    call.2.2.2.2⟩

end Optimized

/-- Direct machine-to-machine refinement. The generated kernel uses 96 bytes
of stack space. The handwritten leaf needs none. -/
theorem sumOfSquares_optimization_correct :
    ArrayRefinement KrakenProof.program Optimized.program 96 0 := by
  intro layout xs ptr mem ra t fits call
  exact KrakenProof.reference_run xs ptr mem ra t fits call
    (Optimized.matchesHead xs) (ArrayReturns Optimized.program 0 xs)
    (Optimized.start xs fits) (Optimized.advance xs fits) (Optimized.complete xs)

end LeanGenTests.Fixtures.SumOfSquares
