import LeanGen.Kraken.Preservation.Arguments

/-! Reconstruction of 64-bit literals from the actual MOVZ and optional
MOVK directives. A zero chunk emits no instruction. -/

set_option autoImplicit false
namespace LeanGen.AArch64
namespace Preservation

open Kraken (WellFormedLayout)

theorem write_read (r : Reg64s) (x : XReg) (v : BitVec 64) :
    (r.setRegOrZr (reg x) v).getRegOrZr64 (reg x).base = v := by
  cases x <;> rfl

theorem write_twice (r : Reg64s) (x : XReg) (v w : BitVec 64) :
    (r.setRegOrZr (reg x) v).setRegOrZr (reg x) w = r.setRegOrZr (reg x) w := by
  cases x <;> rfl

namespace Constant

def part (n i : Nat) := (n >>> i) % 65536

def more (x : XReg) (n : Nat) (i : MovShift .W64) : Program :=
  if part n i.toNat = 0 then []
  else [instr (.MOVK (reg x) (.int64 (.ofNat (part n i.toNat))) i)]

theorem shape (x : XReg) (n : Nat) : constant x n =
    instr (.MOVZ (reg x) (.int64 (.ofNat (part n 0))) .LSL0) ::
      (more x n .LSL16 ++ (more x n .LSL32 ++ more x n .LSL48)) := by
  by_cases a : part n 16 = 0 <;> by_cases b : part n 32 = 0 <;>
    by_cases c : part n 48 = 0 <;>
    unfold part at a b c <;> simp [part, more, constant, List.forIn_cons, a, b, c] <;> rfl

theorem part_eq {n : Nat} (h : n < 2 ^ 64) (i : Nat) :
    BitVec.ofNat 64 (part n i) = (BitVec.ofNat 64 n >>> i) &&& 65535#64 := by
  apply BitVec.eq_of_toNat_eq
  have bound : part n i < 2 ^ 64 := Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 65536)) (by decide)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound, BitVec.toNat_and,
    BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  exact (Nat.and_two_pow_sub_one_eq_mod (n >>> i) 16).symm

def merge (v full : BitVec 64) (i : Nat) :=
  if (full >>> i) &&& 65535#64 = 0 then v
  else (v &&& ~~~(65535#64 <<< i)) ||| ((((full >>> i) &&& 65535#64) &&& 65535#64) <<< i)

private theorem mask (j : Nat) : (65535#64).getLsbD j = decide (j < 16) := by
  change (BitVec.zeroExtend 64 (BitVec.allOnes 16)).getLsbD j = _
  rw [BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  by_cases lt : j < 16
  · simp [lt, show j < 64 by omega]
  · simp [lt]

private def Low (x v : BitVec 64) (n : Nat) :=
  ∀ j, j < 64 → v.getLsbD j = (x.getLsbD j && decide (j < n))

private theorem merge_low {x v : BitVec 64} {i : Nat} (h : Low x v i) :
    Low x (merge v x i) (i+16) := by
  intro j hj
  unfold merge
  split
  · rename_i hz
    rw [h j hj]
    by_cases inChunk : i ≤ j ∧ j < i + 16
    · have bit := congrArg (fun w : BitVec 64 => w.getLsbD (j-i)) hz
      have low : j - i < 16 := by omega
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, mask, Nat.add_sub_of_le inChunk.1,
        low, decide_true, Bool.and_true] at bit
      simp [bit]
    · rw [show decide (j < i) = decide (j < i+16) from decide_eq_decide.mpr (by omega)]
  · simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, h j hj, mask, hj,
      decide_true, Bool.true_and]
    by_cases lt : j < i
    · simp [lt, show j < i + 16 by omega]
    · simp [lt, Nat.add_sub_of_le (Nat.le_of_not_lt lt),
        show (j - i < 16) = (j < i + 16) from propext (by omega)]

theorem complete (x : BitVec 64) :
    merge (merge (merge (((x >>> 0) &&& 65535#64) &&& 65535#64) x 16) x 32) x 48 = x := by
  have start : Low x (((x >>> 0) &&& 65535#64) &&& 65535#64) 16 := by
    intro j _
    simp [mask]
  have finish := merge_low (merge_low (merge_low start))
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simpa [hj] using finish j hj


variable {p : Program} [WellFormedLayout p] {f : Frame} {post : MachineState → Prop}
    {k : Nat} {r : Reg64s} {flags : StatusFlags} {w : Words}
    {n : Nat} {tail : Program}

theorem more_exec (x : XReg) (i : MovShift .W64) (v : BitVec 64) (fit : n < 2 ^ 64)
    (placed : p.drop k = more x n i ++ tail)
    (next : Reaches p f post (k + (more x n i).length)
      (r.setRegOrZr (reg x) (merge v (BitVec.ofNat 64 n) i.toNat)) flags w) :
    Reaches p f post k (r.setRegOrZr (reg x) v) flags w := by
  unfold merge at next
  rw [← part_eq fit] at next
  by_cases zero : part n i.toNat = 0
  · simpa [more, zero] using next
  · have nz : BitVec.ofNat 64 (part n i.toNat) ≠ 0 := by
      intro ez
      have h := congrArg BitVec.toNat ez
      have lt : part n i.toNat < 2 ^ 64 :=
        Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 65536)) (by decide)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt] at h
      exact zero h
    simp only [more, zero, nz, ↓reduceIte, List.length_cons, List.length_nil, List.cons_append,
      List.nil_append] at placed next
    intro mem hm
    apply step_at (at_head placed)
    simp only [instr, Directive.interp, Instr.interp, Operation.interp, ConstExpr.interp!,
      Int64.toInt, BitVec.ofInt_toInt, Int64.toBitVec_ofNat', Reaches.regZr, write_read,
      MachineData.setRegOrZr, write_twice, Kraken.Effects.All]
    exact next mem hm

theorem exec (x : XReg) (fit : n < 2 ^ 64)
    (placed : p.drop k = constant x n ++ tail)
    (next : Reaches p f post (k + (constant x n).length)
      (r.setRegOrZr (reg x) (BitVec.ofNat 64 n)) flags w) :
    Reaches p f post k r flags w := by
  rw [shape] at placed next
  simp only [List.append_assoc, List.cons_append] at placed
  have rest := after_head placed
  have skip {l t : Program} {j : Nat} (h : p.drop j = l ++ t) :
      p.drop (j+l.length) = t := by rw [← List.drop_drop, h, List.drop_left]
  let full := BitVec.ofNat 64 n
  let low := ((full >>> 0) &&& 65535#64) &&& 65535#64
  suffices Reaches p f post (k+1) (r.setRegOrZr (reg x) low) flags w by
    intro mem hm
    apply step_at (at_head placed)
    simp only [instr, Directive.interp, Instr.interp, Operation.interp, ConstExpr.interp!,
      Int64.toInt, BitVec.ofInt_toInt, Int64.toBitVec_ofNat', part_eq fit, MovShift.toNat, BitVec.shiftLeft_zero,
      MachineData.setRegOrZr, Kraken.Effects.All]
    exact this mem hm
  refine more_exec x .LSL16 _ fit rest ?_
  refine more_exec x .LSL32 _ fit (skip rest) ?_
  refine more_exec x .LSL48 _ fit (skip (skip rest)) ?_
  change Reaches _ _ _ _ (r.setRegOrZr (reg x)
    (merge (merge (merge low full 16) full 32) full 48)) _ _
  rw [show merge (merge (merge low full 16) full 32) full 48 = full from complete full]
  simp only [List.length_cons, List.length_append] at next
  rw [show k + ((more x n .LSL16).length + ((more x n .LSL32).length +
    (more x n .LSL48).length) + 1) = k+1 + (more x n .LSL16).length +
    (more x n .LSL32).length + (more x n .LSL48).length by omega] at next
  exact next

end Constant

end Preservation
end LeanGen.AArch64
