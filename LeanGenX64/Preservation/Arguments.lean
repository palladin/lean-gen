import LeanGen.Kraken.Arguments
import LeanGenX64.Preservation.Extend

/-! Procedure arguments and their machine-level representation. The
read-only allocations passed in registers are separated from the stack and
from an arbitrary caller-owned remainder. -/

set_option autoImplicit false
namespace LeanGen.X64
namespace Preservation

open Std.ExtHashMap

def arg (r : Reg64s) (i : Nat) : UInt64 :=
  match argument i with
  | .error _ => 0
  | .ok x => word r x

export LeanGen.Native (Admissible scalar_fits packed packed_len packed_focus Readable Readable.frame)

abbrev Conforms (r : Reg64s) := Native.Conforms (arg r)

theorem argument_bound {i : Nat} {x : Word} (h : argument i = .ok x) : i < 8 := by
  apply Nat.lt_of_not_ge
  intro over
  have none : (#[.arg0, .arg1, .arg2, .arg3, .arg4, .arg5, .arg6, .arg7] : Array Word)[i]? = none :=
    Array.getElem?_eq_none (by simpa using over)
  simp only [argument, none] at h
  contradiction

theorem arg_regs (c : Activation) {i : Nat} {x : Word} (h : argument i = .ok x) :
    word c.regs x = arg c.initial.regs i := by
  rw [arg,h]

namespace Activation
def filled (c : Activation) (i : Nat) (d : MachineData) : Prop :=
  (∃ w, c.storage w d ∧ ∀ j < i, w j = arg c.initial.regs j) ∧
  d.regs = c.regs ∧ d.df = false

theorem filled_zero {c : Activation} {d : MachineData} (h : c.start d) : c.filled 0 d :=
  ⟨⟨_, h.1.choose_spec, fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩, h.2⟩

end Activation

variable {s t : BuildState} {ty : NativeType} {v : Slot} {m : Image} {o : Origin}

theorem parameter_code (h : (Build.parameter ty).run s = .ok (v, t)) :
    s.code.toList <+: t.code.toList ∧ t.size = s.size + 8 ∧
    t.params.size = s.params.size + 1 := by
  obtain ⟨r, _, _, _, rfl⟩ := parameter_ok h
  simp only [spill, Array.size_push]
  split <;> simp

theorem parameter_before (h : (Build.parameter ty).run s = .ok (v, t))
    (p : Loaded m o t) : Loaded m o s :=
  p.prefix (parameter_code h).1

theorem parameter_exec (c : Activation) (h : (Build.parameter ty).run s = .ok (v, t))
    (aligned : s.size = s.params.size * 8) (fits : t.size ≤ c.final.size)
    (placed : Loaded m o t) (valid : Admissible ty (arg c.initial.regs s.params.size)) :
    Simulates m o s t (.ok ()) (c.filled s.params.size) (fun _ => c.filled t.params.size) := by
  obtain ⟨x, hx, _, _, rfl⟩ := parameter_ok h
  let i := s.params.size
  have room : i < c.capacity := by
    have := c.space
    change s.size + 8 ≤ _ at fits
    unfold i
    omega
  have argEq := arg_regs c hx
  intro d hd
  obtain ⟨⟨w, hw, old⟩, regs, df⟩ := hd
  let target := At m o (spill s ty x) (c.filled (spill s ty x).params.size)
  suffices Reaches m.program c.frame target (pos o s) c.regs d.status w by
    obtain ⟨r,z,flags,df',mem⟩ := d
    change r = _ at regs
    change df' = _ at df
    subst r df'
    exact m.lift (this z mem hw)
  let mid := if ty.bytes < 8 then push s (.extend x (Build.subword ty.bytes) false) else s
  have store : Loaded m o (push mid (.store .double x .stack s.size)) := by
    unfold mid
    split <;> simp_all only [spill, ↓reduceIte, Loaded, push]
  have finish : Reaches m.program c.frame target (pos o mid) c.regs d.status w := by
    refine Reaches.store (i := i) store room ?_ ?_
    · rw [aligned]
      rfl
    rw [argEq]
    intro z mem hm
    apply Eventually.done
    refine ⟨?_, ⟨_, hm, ?_⟩, rfl, rfl⟩
    · simp only [mid, spill, pos, push]
      split <;> rfl
    · intro j hj
      change j < (s.params.push ty).size at hj
      rw [Array.size_push] at hj
      by_cases he : j = i
      · subst j
        exact ite_eq_left rfl
      · exact (ite_eq_right he).trans (old j (by unfold i at he; omega))
  unfold mid at finish store
  split at finish
  · rename_i small
    rw [ite_eq_left small] at store
    refine extend_step (small_bytes small valid.1) store.init ?_
    have fix : narrow (ty.bytes*8) (word c.regs x).toBitVec = (word c.regs x).toBitVec := by
      rw [argEq]
      apply BitVec.eq_of_toNat_eq
      rw [narrow, BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show (arg c.initial.regs s.params.size).toBitVec.toNat < 2 ^ _ from valid.2),
        Nat.mod_eq_of_lt (arg ..).toBitVec.isLt]
    rw [ite_eq_right (by decide : ¬ false = true), fix, word_set_self]
    exact finish
  · exact finish

variable {env : Cde.Dim.Env} {R S : Relation env} {args : List Actual}

theorem Formals.prefixCode (h : Formals env R s args S t) :
    s.code.toList <+: t.code.toList ∧ s.size ≤ t.size := by
  induction h with
  | nil => exact ⟨List.prefix_refl _, Nat.le_refl _⟩
  | scalar p _ ih =>
    obtain ⟨code, size, _⟩ := parameter_code p
    exact ⟨code.trans ih.1, by have := ih.2; omega⟩
  | array _ p q _ ih =>
    obtain ⟨a, size, _⟩ := parameter_code p
    obtain ⟨b, size', _⟩ := parameter_code q
    exact ⟨a.trans (b.trans ih.1), by have := ih.2; dsimp only at this; omega⟩

/-- All spills succeed with the actual word values in exactly the slots
recorded in the compiler's bindings. No register or flag changes. -/
theorem Formals.execute (c : Activation) {P : DataMem → Prop} (h : Formals env R s args S t)
    (aligned : s.size = s.params.size * 8) (fits : t.size ≤ c.final.size)
    (placed : Loaded m o t) (passed : Conforms c.initial.regs P s.params.size args) :
    Simulates m o s t (.ok ()) (c.filled s.params.size) (fun _ => c.filled t.params.size) := by
  induction h with
  | nil => exact Simulates.pure fun _ h => h
  | @scalar _ _ s u t k x v rest p tail ih =>
    obtain ⟨_, size, params⟩ := parameter_code p
    obtain ⟨inPlace, left⟩ := passed
    have load := parameter_exec c p aligned (Nat.le_trans tail.prefixCode.2 fits)
      (placed.prefix tail.prefixCode.1) inPlace.1
    have next := ih (by omega) fits placed (by rw [params]; exact left)
    intro d hd
    exact Observes.before (load d hd) (fun _ h => next.post h)
  | @array _ _ s u v t k xs len ptr rest _ p q tail ih =>
    obtain ⟨_, size, params⟩ := parameter_code p
    obtain ⟨_, size', params'⟩ := parameter_code q
    obtain ⟨_, _, left⟩ := passed
    have avail : v.size ≤ c.final.size := Nat.le_trans tail.prefixCode.2 fits
    have atV : Loaded m o v := placed.prefix tail.prefixCode.1
    have a := parameter_exec c p aligned (by omega) (parameter_before q atV)
      ⟨by decide, (arg ..).toBitVec.isLt⟩
    have b := parameter_exec c q (by omega) avail atV ⟨by decide, (arg ..).toBitVec.isLt⟩
    have cont := ih (by dsimp only; omega) fits placed (by dsimp only; rw [params', params]; exact left)
    intro d hd
    apply Observes.before (a d hd)
    intro q hq
    apply Observes.before (b.post hq)
    exact fun _ h => cont.post h

end Preservation
end LeanGen.X64
