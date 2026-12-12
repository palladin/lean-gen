import LeanGen.Kraken.Steps
import LeanGen.AArch64Cde
import LeanGen.Semantics.Proc

/-! Source-to-machine agreement at a procedure boundary. The observation
uses Kraken's unbounded execution relation. No concrete fuel or test harness
participates in the theorem. -/

set_option autoImplicit false

namespace LeanGen.AArch64
open Kraken.AArch64.AAPCS64
open Std.ExtHashMap

/-- The uniformity proof carried by a kernel transfers link validation from the
actual compiler to the direct interpreter, for every procedure signature. -/
theorem runKernel_of_compileKernel {ps : List CdeTop.Param} {r : Cde.Scalar} {name : String}
    {p : CdeTop.Kernel ps r} {fs : Module} (compiled : AArch64Cde.compileKernel name p = .ok fs) :
    Semantics.runKernel name p = .ok (Semantics.kernelFunction p) := by
  apply Semantics.runKernel_of_validate
  have same : Semantics.describeKernel p (fun _ => 0) = (p AArch64Cde.top).describe :=
    funext (Semantics.describeKernel_eq p (fun _ => 0))
  rw [same]
  exact AArch64Cde.validate_of_compileKernel compiled

/-- The caller supplies the length in X0, the address in X1, a disjoint stack
area and an arbitrary remaining memory. The same bytes must be returned. -/
def inputWords (xs : Array UInt64) (base : UInt64) (rest : DataMem) : DataMem → Prop :=
  cells base.toBitVec (fun i => xs[i]?.getD 0) xs.size ⋆ Eq rest

private def encoded (w : Words) (n : Nat) :=
  ((List.range n).map w).flatMap UInt64.toBytes

private theorem encoded_succ (w : Words) (n : Nat) :
    encoded w (n+1) = encoded w n ++ (w n).toBytes := by
  simp [encoded, List.range_succ]

private theorem encoded_length (w : Words) (n : Nat) : (encoded w n).length = n*8 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [encoded_succ, List.length_append, UInt64.toBytes_length, ih, Nat.succ_mul]

private theorem cells_bytes (w : Words) (n : Nat) (base : BitVec 64) (fits : n*8 ≤ 2^64) :
    cells base w n = Eq ((encoded w n).At base) := by
  induction n with
  | zero =>
    funext m
    apply propext
    change m = ∅ ↔ ([].At base : DataMem) = m
    simp [List.At, eq_comm]
  | succ n ih =>
    rw [encoded_succ, Mem.At_append_sep _ _ _ (by
      rw [encoded_length, UInt64.toBytes_length]; omega), encoded_length, cells,
      ih (by omega), sep_comm]
    rfl

/-- The word view agrees with the exact contiguous byte representation used
when passing an array to the Kraken machine. -/
theorem inputWords_bytes (xs : Array UInt64) (base : UInt64) (rest : DataMem)
    (fits : xs.size * 8 ≤ 2^64) :
    inputWords xs base rest = Eq ((xs.toList.flatMap UInt64.toBytes).At base.toBitVec) ⋆ Eq rest := by
  have contents : (List.range xs.size).map (fun i => xs[i]?.getD 0) = xs.toList := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      have bound : i < xs.size := by simpa using hi
      simp [bound]
  rw [inputWords, cells_bytes _ _ _ fits, encoded, contents]

def arrayCall (xs : Array UInt64) (base : UInt64) (rest : DataMem) (bytes : Nat)
    (ra : Int64) (t : MachineData) : Prop :=
  t.regs.X0 = xs.size.toUInt64 ∧ t.regs.X1 = base ∧
  Call bytes (inputWords xs base rest) ra t

/-- The result comes directly from the source evaluator. The same relation
also requires that the stack pointer, callee-saved registers and caller memory
survive the call. -/
def arrayReturn (xs : Array UInt64) (base : UInt64) (rest : DataMem) (bytes : Nat)
    (ra : Int64) (source : Except Semantics.Fault UInt64) (t s : MachineData) : Prop :=
  source = .ok s.regs.X0 ∧ Ret bytes (inputWords xs base rest) ra t s

/-- Total correctness for a read-only UInt64-array procedure. Arbitrary initial
registers, stack bytes, placement and return address are quantified by CallSpec. -/
def ArrayAgrees (p : Program) (name : String) (bytes : Nat)
    (source : Array UInt64 → Except Semantics.Fault UInt64) : Prop :=
  ∃ h : name ∈ Kraken.Program.labels p, ∀ [Kraken.WellFormedLayout p] (ra : Int64)
    (xs : Array UInt64) (base : UInt64) (rest : DataMem), xs.size * 8 ≤ 2 ^ 64 →
    CallSpec p name ra (arrayCall xs base rest bytes ra)
      (arrayReturn xs base rest bytes ra (source xs)) h

/-- Agreement only concerns programs that actually come out of the compiler. -/
def ArrayKernelCorrect (kernel : CdeTop.Kernel [.array .u64] .u64)
    (name : String) (bytes : Nat) : Prop :=
  ∃ p : Program, (AArch64Cde.compileKernel name kernel).map Module.program = .ok p ∧
    ArrayAgrees p name bytes (Semantics.evalKernel kernel)

end LeanGen.AArch64
