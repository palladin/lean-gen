import LeanGen.Kraken.Steps

/-! A verified counted loop over an array length. The invariant relates the
stack slots and caller memory at each index. A client proves a single body
iteration and the exit path, for any values in the scratch registers. -/

set_option autoImplicit false
namespace LeanGen.AArch64
open Kraken (WellFormedLayout)

/-- The only registers changed by the comparison and the example loop bodies. -/
def scratch (r : Reg64s) (a b : UInt64) : Reg64s := { r with X9 := a, X10 := b }

namespace scratch

theorem x9 (r : Reg64s) (a b : UInt64) :
    (scratch r a b).getRegOrZr64 RegOrZr.X9.base = a.toBitVec := rfl

theorem x10 (r : Reg64s) (a b : UInt64) :
    (scratch r a b).getRegOrZr64 RegOrZr.X10.base = b.toBitVec := rfl

theorem x9sp (r : Reg64s) (a b : UInt64) :
    (scratch r a b).getRegOrSp64 RegOrSp.X9.base = a.toBitVec := rfl

theorem getSp (r : Reg64s) (a b : UInt64) :
    (scratch r a b).getRegOrSp64 RegOrSp.SP.base = r.SP.toBitVec := rfl

theorem set9 (r : Reg64s) (a b : UInt64) (v : BitVec 64) :
    (scratch r a b).setRegOrZr .X9 v = scratch r (.ofBitVec v) b := rfl

theorem set10 (r : Reg64s) (a b : UInt64) (v : BitVec 64) :
    (scratch r a b).setRegOrZr .X10 v = scratch r a (.ofBitVec v) := rfl

theorem set9sp (r : Reg64s) (a b : UInt64) (v : BitVec 64) :
    (scratch r a b).setRegOrSp .X9 v = scratch r (.ofBitVec v) b := rfl

theorem set10sp (r : Reg64s) (a b : UInt64) (v : BitVec 64) :
    (scratch r a b).setRegOrSp .X10 v = scratch r a (.ofBitVec v) := rfl

end scratch

/-- The actual comparison, including the branch target in the enclosing
program. The bound is in slot zero and the counter is in slot `slot`. -/
structure Counted (p : Program) (k stop slot : Nat) (head done : String) : Prop where
  label : p[k]? = some (.label head)
  index : p[k+1]? = some (instr (.LDR .X9 (.addr (mem .SP (slot*8)))))
  size : p[k+2]? = some (instr (.LDR .X10 (.addr (mem .SP 0))))
  compare : p[k+3]? = some (instr (.SUBS_s .XZR .X9 ⟨.X10, 0, .LSL⟩))
  branch : p[k+4]? = some (instr (.B_cond .CS (.label done)))
  exit : p.findIdx? (·.isLabel done) = some stop

/-- Induction on the number of unprocessed elements proves unbounded
execution of the loop, including the zero-trip case. -/
theorem Counted.run {p : Program} [WellFormedLayout p] {k stop slot : Nat} {head done : String}
    (code : Counted p k stop slot head done) (n : Nat) (r : Reg64s)
    (frame : Nat → Frame) (post : MachineState → Prop) (I : Nat → Words → Prop)
    (fits : n < UInt64.size) (aligned : r.SP.toBitVec % 16#64 = 0#64)
    (space : ∀ i, r.SP.toBitVec = (frame i).start ∧ slot < (frame i).count)
    (slots : ∀ {i w}, I i w → w 0 = n.toUInt64 ∧ w slot = i.toUInt64)
    (body : ∀ {i w}, i < n → I i w → ∀ a b t,
      (∀ w', I (i+1) w' → ∀ a' b' t', Reaches p (frame (i+1)) post k (scratch r a' b') t' w') →
      Reaches p (frame i) post (k+5) (scratch r a b) t w)
    (leave : ∀ {w}, I n w → ∀ a b t, Reaches p (frame n) post stop (scratch r a b) t w)
    {i : Nat} {w : Words} (hi : i ≤ n) (inv : I i w) (a b : UInt64) (t : StatusFlags) :
    Reaches p (frame i) post k (scratch r a b) t w := by
  obtain ⟨base, room⟩ := space i
  refine Reaches.label code.label ?_
  refine Reaches.ldr .X9 .SP _ slot code.index (Reaches.aligned_sp aligned) room ?_ ?_
  · exact congrArg (fun x => wordAddr x slot) base
  refine Reaches.ldr .X10 .SP 0 0 code.size (Reaches.aligned_sp aligned)
    (Nat.lt_of_le_of_lt (Nat.zero_le _) room) ?_ ?_
  · exact congrArg (fun x => wordAddr x 0) base
  refine Reaches.compare .X9 .X10 code.compare ?_
  intro flags hc
  refine Reaches.branch done stop code.branch code.exit ?_
  change flags.c = decide ((w 0).toNat ≤ (w slot).toNat) at hc
  rw [(slots inv).1, (slots inv).2, show i.toUInt64.toNat = i from
    UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt hi fits), show n.toUInt64.toNat = n from
    UInt64.toNat_ofNat_of_lt' fits] at hc
  by_cases more : i < n
  · simp only [hc, decide_eq_true_eq, ite_eq_right (Nat.not_le.mpr more)]
    refine body more inv _ _ flags ?_
    intro w' inv' a' b' t'
    exact code.run n r frame post I fits aligned space slots body leave more inv' a' b' t'
  · have eq := Nat.le_antisymm hi (Nat.le_of_not_lt more)
    subst i
    simp only [hc, decide_eq_true_eq, Nat.le_refl, ↓reduceIte]
    exact leave inv _ _ flags
termination_by n - i
decreasing_by omega

end LeanGen.AArch64
