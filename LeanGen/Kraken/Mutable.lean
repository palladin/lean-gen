import LeanGen.Kraken.Correctness

/-! A writable-buffer calling convention and a rule for a single in-place map
iteration. The observation includes the returned buffer as well as X0. -/

set_option autoImplicit false
namespace LeanGen.AArch64
open Kraken.AArch64.AAPCS64
open Std.ExtHashMap

def buffer32 (xs : List UInt32) (ptr : UInt64) (rest : DataMem) : DataMem → Prop :=
  Eq ((xs.flatMap UInt32.toBytes).At ptr.toBitVec) ⋆ Eq rest

def mutCall (xs : Array UInt32) (ptr : UInt64) (rest : DataMem) (bytes : Nat)
    (ra : Int64) (t : MachineData) : Prop :=
  t.regs.X0 = xs.size.toUInt64 ∧ t.regs.X1 = ptr ∧
  Call bytes (buffer32 xs.toList ptr rest) ra t

def mutReturn (ptr : UInt64) (rest : DataMem) (bytes : Nat) (ra : Int64)
    (source : Except Semantics.Fault (UInt64 × Array UInt32)) (t s : MachineData) : Prop :=
  ∃ ys : Array UInt32, source = .ok (s.regs.X0, ys) ∧
    Ret bytes (buffer32 ys.toList ptr rest) ra t s

def MutArrayKernelCorrect (kernel : CdeTop.MutArrayKernel .u32 .u64)
    (name : String) (bytes : Nat) : Prop :=
  ∃ p : Program, (AArch64Cde.compileMutArray name kernel).map Native.Function.code = .ok p ∧
    ∃ h : name ∈ Kraken.Program.labels p, ∀ [Kraken.WellFormedLayout p] (ra : Int64)
    (xs : Array UInt32) (ptr : UInt64) (rest : DataMem), xs.size * 4 ≤ 2 ^ 64 →
    CallSpec p name ra (mutCall xs ptr rest bytes ra)
      (mutReturn ptr rest bytes ra (Semantics.runMutArray kernel xs)) h

/-- At index i only the prefix preceding i has been overwritten. -/
def mapPrefix (f : UInt32 → UInt32) (xs : Array UInt32) (i : Nat) : List UInt32 :=
  ((xs.toList.take i).map f) ++ xs.toList.drop i

private theorem byteLength (xs : List UInt32) :
    (xs.flatMap UInt32.toBytes).length = xs.length * 4 := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp [ih, UInt32.toBytes_length, Nat.add_mul, Nat.add_comm]

/-- Isolate the next element from both the surrounding array and the stack. -/
private theorem isolate {l r : List UInt32} (ptr : UInt64) (rest : DataMem)
    (S : DataMem → Prop) (fits : (l.length + 1 + r.length) * 4 ≤ 2^64) :
    ∃ R, ∀ x : UInt32, S ⋆ buffer32 (l ++ x :: r) ptr rest =
      Eq (x.At (wordAddr32 ptr.toBitVec l.length)) ⋆ R := by
  let addr := wordAddr32 ptr.toBitVec l.length
  refine ⟨(S ⋆ Eq ((l.flatMap UInt32.toBytes).At ptr.toBitVec)) ⋆
    (Eq ((r.flatMap UInt32.toBytes).At (addr + 4#64)) ⋆ Eq rest), ?_⟩
  intro x
  unfold buffer32
  rw [List.flatMap_append, List.flatMap_cons, Mem.At_append_sep _ _ _ (by
        rw [List.length_append, UInt32.toBytes_length, byteLength, byteLength]; omega),
      byteLength, Mem.At_append_sep _ _ _ (by rw [UInt32.toBytes_length, byteLength]; omega),
      UInt32.toBytes_length]
  rw [sep_assoc, ← sep_assoc S, sep_assoc (_ : DataMem → Prop) (_ : DataMem → Prop) (Eq rest),
    sep_comm_l]
  rfl

theorem mapPrefix_step {xs : Array UInt32} {i : Nat} {ptr : UInt64} {rest m : DataMem}
    {S : DataMem → Prop} {f : UInt32 → UInt32} (hi : i < xs.size)
    (fits : xs.size * 4 ≤ 2^64) (hm : m =⋆ S ⋆ buffer32 (mapPrefix f xs i) ptr rest) :
    Mem.loadInt m (wordAddr32 ptr.toBitVec i) 4 = some (Int.ofBytes xs[i].toBytes) ∧
    Mem.storeInt m (wordAddr32 ptr.toBitVec i) 4 (f xs[i]).toBitVec.toInt =⋆
      S ⋆ buffer32 (mapPrefix f xs (i+1)) ptr rest := by
  have bound : i < xs.toList.length := by simpa
  have len : ((xs.toList.take i).map f).length = i := by
    simp [Nat.min_eq_left (Nat.le_of_lt hi)]
  obtain ⟨R, split⟩ := isolate (l := (xs.toList.take i).map f)
    (r := xs.toList.drop (i+1)) ptr rest S (by rw [len, List.length_drop, Array.length_toList]; omega)
  rw [len] at split
  rw [mapPrefix, List.drop_eq_getElem_cons bound, Array.getElem_toList, split] at hm
  refine ⟨Mem.loadInt_sep _ _ _ _ _ hm (UInt32.toBytes_length _) (by decide), ?_⟩
  rw [mapPrefix, List.take_succ_eq_append_getElem bound, Array.getElem_toList,
    List.map_append, List.append_assoc, List.map_singleton, List.singleton_append, split]
  exact Mem.storeInt_sep _ _ _ _ _ ⟨hm, UInt32.toBytes_length _⟩ _

end LeanGen.AArch64
