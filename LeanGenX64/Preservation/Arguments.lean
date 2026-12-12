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

def packed (k : Cde.Scalar) (xs : Array k.denote) : List UInt8 :=
  xs.toList.flatMap fun x => Int.toBytes (k.width / 8) (k.toBits x)

def caller (r : Reg64s) (rest : DataMem) : Nat → List Actual → DataMem → Prop
  | _, [] => Eq rest
  | i, .scalar _ _ :: as => caller r rest (i+1) as
  | i, .array k xs :: as =>
    Eq ((packed k xs).At (arg r (i+1)).toBitVec) ⋆ caller r rest (i+2) as

/-- Scalar arguments are zero-extended bit patterns, including signed
scalars. Buffers must fit the 64-bit address space. -/
def Passed (r : Reg64s) : Nat → List Actual → Prop
  | _, [] => True
  | i, .scalar k x :: as => arg r i = (k.toBits x).toUInt64 ∧ Passed r (i+1) as
  | i, .array k xs :: as => arg r i = xs.size.toUInt64 ∧ xs.size < 2 ^ 64 ∧
    xs.size * (k.width / 8) ≤ 2 ^ 64 ∧ Passed r (i+2) as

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

def Admissible (ty : NativeType) (v : UInt64) : Prop :=
  0 < ty.bytes * 8 ∧ v.toNat < 2 ^ (ty.bytes * 8)

theorem scalar_fits {k : Cde.Scalar} (x : k.denote) :
    Admissible (.scalar k) (k.toBits x).toUInt64 := by
  have width : (LeanGen.Native.NativeType.scalar k).bytes * 8 = k.width := by
    cases k with
    | int i => cases i <;> rfl
    | _ => rfl
  unfold Admissible
  rw [width]
  have sizes : 0 < k.width ∧ k.width ≤ 64 := by
    cases k with
    | int i => cases i <;> decide
    | _ => decide
  have bound := k.toBits_lt x
  have fits : k.toBits x < UInt64.size :=
    Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) sizes.2)
  exact ⟨sizes.1, by rw [Nat.toUInt64, UInt64.toNat_ofNat_of_lt' fits]; exact bound⟩


theorem focus_bytes {a : BitVec 64} {l x r : List UInt8} (h : l.length + x.length + r.length ≤ 2^64) :
    Eq ((l ++ x ++ r).At a) =
      Eq (x.At (a + BitVec.ofNat 64 l.length)) ⋆
        (Eq (l.At a) ⋆ Eq (r.At (a + BitVec.ofNat 64 (l.length+x.length)))) := by
  rw [Mem.At_append_sep _ _ _ (by rw [List.length_append]; exact h),
    Mem.At_append_sep _ _ _ (by omega), List.length_append, sep_assoc, sep_comm_l]



section
variable {k : Cde.Scalar} {xs : Array k.denote} {addr : UInt64} {i : Nat}

theorem packed_len (l : List k.denote) :
    (l.flatMap fun x => Int.toBytes (k.width / 8) (k.toBits x)).length = l.length * (k.width / 8) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons, List.length_append, Int.toBytes_length, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem packed_focus (hi : i < xs.size) (le : xs.size * (k.width/8) ≤ 2^64) :
    ∃ tail, Eq ((packed k xs).At addr.toBitVec) =
      Eq ((Int.toBytes (k.width/8) (k.toBits xs[i])).At
        (addr + (i * (k.width/8)).toUInt64).toBitVec) ⋆ tail := by
  let encode := fun x => Int.toBytes (k.width / 8) (k.toBits x)
  let left := (xs.toList.take i).flatMap encode
  let right := (xs.toList.drop (i+1)).flatMap encode
  have bound : i < xs.toList.length := by simpa
  have eq : packed k xs = left ++ encode xs[i] ++ right := by
    have split : xs.toList = xs.toList.take i ++ xs.toList[i] :: xs.toList.drop (i+1) := by
      rw [List.getElem_cons_drop bound, List.take_append_drop]
    change xs.toList.flatMap encode = _
    conv => lhs; rw [split, List.flatMap_append, List.flatMap_cons, Array.getElem_toList, ← List.append_assoc]
  have size := packed_len (k := k) xs.toList
  change (packed k xs).length = _ at size
  rw [eq, List.length_append, List.length_append, Array.length_toList] at size
  have ll : left.length = i * (k.width/8) := by
    unfold left encode
    rw [packed_len, List.length_take, Nat.min_eq_left (Nat.le_of_lt bound)]
  rw [eq, focus_bytes (Nat.le_trans (Nat.le_of_eq size) le), ll]
  exact ⟨_,rfl⟩

end

/-- Each element can be isolated in the same footprint. Two arguments
can therefore refer to overlapping read-only storage. -/
def Readable (P : DataMem → Prop) (k : Cde.Scalar) (xs : Array k.denote) (addr : UInt64) : Prop :=
  ∀ i (hi : i < xs.size), ∃ x : UInt64, Admissible (.scalar k) x ∧ Runtime.decode k x = xs[i] ∧
    ∃ tail, P = Eq ((Int.toBytes (k.width/8) x.toNat).At
      (addr + (i * (k.width/8)).toUInt64).toBitVec) ⋆ tail

def Conforms (r : Reg64s) (P : DataMem → Prop) : Nat → List Actual → Prop
  | _, [] => True
  | i, .scalar k x :: as =>
    (Admissible (.scalar k) (arg r i) ∧ Runtime.decode k (arg r i) = x) ∧ Conforms r P (i+1) as
  | i, .array k xs :: as =>
    (arg r i).toNat = xs.size ∧ Readable P k xs (arg r (i+1)) ∧ Conforms r P (i+2) as

theorem Readable.frame {P Q : DataMem → Prop} {k : Cde.Scalar} {xs : Array k.denote} {addr : UInt64}
    (h : Readable P k xs addr) : Readable (Q ⋆ P) k xs addr := by
  intro i hi
  obtain ⟨x,ok,eq,rest,split⟩ := h i hi
  exact ⟨x,ok,eq,_,by rw [split,sep_comm_l]⟩

theorem Conforms.frame {P Q : DataMem → Prop} {r : Reg64s} {i : Nat} {args : List Actual}
    (h : Conforms r P i args) : Conforms r (Q ⋆ P) i args := by
  induction args generalizing i with
  | nil => trivial
  | cons a xs ih =>
    cases a with
    | scalar => exact ⟨h.1, ih h.2⟩
    | array => exact ⟨h.1, h.2.1.frame, ih h.2.2⟩

theorem Passed.conforms {r : Reg64s} {rest : DataMem} {i : Nat} {args : List Actual}
    (h : Passed r i args) : Conforms r (caller r rest i args) i args := by
  induction args generalizing i with
  | nil => trivial
  | cons a xs ih =>
    cases a with
    | scalar k x =>
      refine ⟨?_,ih h.2⟩
      have fits : k.toBits x < UInt64.size :=
        Nat.lt_of_lt_of_le (k.toBits_lt _) (Nat.pow_le_pow_right (by decide) (by
          cases k with
          | int i => cases i <;> decide
          | _ => decide : k.width ≤ 64))
      rw [h.1]
      exact ⟨scalar_fits x,by rw [Runtime.decode,Nat.toUInt64,UInt64.toNat_ofNat_of_lt' fits,
        Cde.Scalar.ofBits_toBits]⟩
    | array k ys =>
      obtain ⟨len,sz,le,tail⟩ := h
      refine ⟨by rw [len,Nat.toUInt64,UInt64.toNat_ofNat_of_lt' sz],?_,(ih tail).frame⟩
      intro j hj
      have fits : k.toBits ys[j] < UInt64.size :=
        Nat.lt_of_lt_of_le (k.toBits_lt _) (Nat.pow_le_pow_right (by decide) (by
          cases k with
          | int i => cases i <;> decide
          | _ => decide : k.width ≤ 64))
      obtain ⟨part,focus⟩ := packed_focus (addr := arg r (i+1)) hj le
      refine ⟨_,scalar_fits ys[j],?_,part ⋆ caller r rest (i+2) xs,?_⟩
      · rw [Runtime.decode,Nat.toUInt64,UInt64.toNat_ofNat_of_lt' fits,Cde.Scalar.ofBits_toBits]
      · rw [caller,focus,sep_assoc,Nat.toUInt64,UInt64.toNat_ofNat_of_lt' fits]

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
