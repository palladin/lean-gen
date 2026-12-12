import LeanGen.Kraken.Preservation.Constant

/-! General slot loads. Both the return register and the registers used by
arithmetic and control flow are covered by this single instruction lemma. -/

set_option autoImplicit false
namespace LeanGen.AArch64
namespace Preservation

open Kraken (WellFormedLayout)

variable {s t : BuildState} {m : Image} {o : Nat}

theorem pushed {ds : Program} (h : (ds.forM Build.push).run s = .ok ((), t)) :
    t.code.toList = s.code.toList ++ ds := by
  induction ds generalizing s with
  | nil =>
    have eq : s = t := (Prod.mk.inj (Except.ok.inj h)).2
    simp [eq]
  | cons d ds ih =>
    change (ds.forM Build.push).run (push s d) = _ at h
    simpa [push] using ih h

theorem Loaded.append {ds : Program} (h : Loaded m o t)
    (code : t.code.toList = s.code.toList ++ ds) :
    ∃ tail, m.program.drop (pos o s) = ds ++ tail ∧ pos o t = pos o s + ds.length := by
  obtain ⟨tail, ht⟩ := h
  refine ⟨tail, ?_, ?_⟩
  · rw [pos, ← List.drop_drop, ← ht, code, List.append_assoc, ← Array.length_toList, List.drop_left]
  · have eq := congrArg List.length code
    simp only [Array.length_toList, List.length_append] at eq
    rw [pos, pos, eq, Nat.add_assoc]

/-- Every loadable value is either a literal, a previously initialized
word in the frame, or the address of local storage. -/
inductive Holds (c : Activation) (w : Words) : Slot → UInt64 → Prop
  | lit {n} : n < 2 ^ 64 → Holds c w (.literal n) n.toUInt64
  | slot {i} : i < c.capacity → Holds c w (.stack (i*8)) (w i)
  | addr {off} : Holds c w (.address off) (c.sp + off.toUInt64)

theorem write_sp (r : Reg64s) (x : XReg) (v : BitVec 64) :
    r.setRegOrSp (base x) v = r.setRegOrZr (reg x) v := by
  cases x <;> rfl

theorem read_sp (r : Reg64s) (x : XReg) (v : BitVec 64) :
    (r.setRegOrZr (reg x) v).getRegOrSp64 (base x).base = v := by
  cases x <;> rfl

variable {post : MachineState → Prop} {r : Reg64s} {flags : StatusFlags} {w : Words}

theorem addPage {p : Program} [WellFormedLayout p] {k : Nat} {f : Frame}
    (x : XReg) (n : Nat) (v : BitVec 64)
    (hd : p[k]? = some (instr (.ADD_e (base x) (base x) (.imm ⟨.int64 (.ofNat n), .S12⟩))))
    (h : Reaches p f post (k+1)
      (r.setRegOrZr (reg x) (v + BitVec.ofNat 64 (n*4096))) flags w) :
    Reaches p f post k (r.setRegOrZr (reg x) v) flags w := by
  intro m hm
  apply step_at hd
  simp only [instr, Directive.interp, Instr.interp, Kraken.Effects.All, Operation.interp,
    ExtOrImmReg.interp, ConstExpr.interp!, MachineData.setRegOrSp, Reaches.regSp,
    shifted, write_sp, read_sp, write_twice]
  exact h m hm

theorem load_exec {c : Activation} {a : Slot} {v : UInt64} {x : XReg}
    (built : (Build.load x a).run s = .ok ((), t)) (placed : Loaded m o t)
    (sp : r.SP = c.sp) (value : Holds c w a v)
    (next : Reaches m.program c.frame post (pos o t) (r.setRegOrZr (reg x) v.toBitVec) flags w) :
    Reaches m.program c.frame post (pos o s) r flags w := by
  have spEq : r.getRegOrSp64 RegOrSp.SP.base = c.sp.toBitVec := congrArg UInt64.toBitVec sp
  cases value with
  | @lit n fits =>
    obtain ⟨tail, prog, endEq⟩ := placed.append (pushed (ds := constant x n) (s := s) built)
    rw [endEq] at next
    exact Constant.exec x fits prog next
  | @slot i hi =>
    have eq : push s (instr (.LDR (reg x) (.addr (mem .SP (i*8))))) = t :=
      (Prod.mk.inj (Except.ok.inj built)).2
    subst t
    rw [pos_push] at next
    refine Reaches.ldr _ .SP _ i placed.last (Reaches.aligned_sp ?_)
      (Nat.lt_trans hi (Nat.lt_add_of_pos_right (by decide))) ?_ next
    · exact sp ▸ c.alignment.2.2
    · rw [spEq]; rfl
  | @addr off =>
    let low := push s (instr (.ADD_e (base x) .SP (Int64.ofNat (off % 4096))))
    rw [Build.load] at built
    by_cases large : off ≥ 4096
    · rw [ite_eq_left large] at built
      have eq : push low (instr (.ADD_e (base x) (base x)
          (.imm ⟨.int64 (.ofNat (off/4096)), .S12⟩))) = t := (Prod.mk.inj (Except.ok.inj built)).2
      subst t
      refine Reaches.add (base x) .SP _ placed.init.last ?_
      rw [write_sp, spEq]
      have hd := placed.last
      unfold low at hd next
      rw [pos_push] at hd
      rw [pos_push, pos_push] at next
      apply addPage x _ _ hd
      rw [BitVec.add_assoc, ← BitVec.ofNat_add,
        show off % 4096 + off / 4096 * 4096 = off by omega]
      exact next
    · rw [ite_eq_right large] at built
      have eq : low = t := (Prod.mk.inj (Except.ok.inj built)).2
      subst t
      unfold low at placed next
      rw [pos_push] at next
      refine Reaches.add (base x) .SP _ placed.last ?_
      rw [write_sp, spEq, Nat.mod_eq_of_lt (by omega)]
      exact next

end Preservation
end LeanGen.AArch64
