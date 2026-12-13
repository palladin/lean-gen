import LeanGen.Kraken.Bytes
import LeanGen.Kraken.Native
import LeanGen.Kraken.RuntimeCorrectness

/-! The two calling conventions use the same scalar bit patterns and packed
array contents. The target supplies the argument registers and stack layout. -/

set_option autoImplicit false

namespace LeanGen.Native
open Std.ExtHashMap

theorem nativeWidth (k : Cde.Scalar) : (NativeType.scalar k).bytes * 8 = k.width := by
  cases k with
  | int i => cases i <;> rfl
  | _ => rfl

variable {n off : Nat}

def Width (n : Nat) := n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8

theorem Width.pos (h : Width n) : 0 < n := by unfold Width at h; omega
theorem Width.fit (h : Width n) (eq : off % n = 0) : off % 8 + n ≤ 8 := by
  rcases h with rfl | rfl | rfl | rfl <;> omega

theorem native_width {ty : NativeType} (h : 0 < ty.bytes) : Width ty.bytes := by
  cases ty with
  | scalar k =>
    cases k with
    | int i => cases i <;> unfold Width <;> decide
    | _ => unfold Width; decide
  | unit => contradiction
  | _ => unfold Width; decide

theorem leaf_width {t : Cde.Ty} (base : Cde.IsBase t) : Width (leafType t).bytes := by
  induction base with
  | scalar k => exact native_width (ty := .scalar k) (by
      cases k with
      | int i => cases i <;> decide
      | _ => decide)
  | array _ ih => exact ih
  | _ => unfold Width; exact of_decide_eq_true rfl

/-- A scalar or address fits in the number of bytes prescribed by its type. -/
def Admissible (ty : NativeType) (v : UInt64) : Prop :=
  0 < ty.bytes * 8 ∧ v.toNat < 2 ^ (ty.bytes * 8)

theorem scalar_fits {k : Cde.Scalar} (x : k.denote) :
    Admissible (.scalar k) (k.toBits x).toUInt64 := by
  unfold Admissible
  rw [nativeWidth, k.toBits_toUInt64]
  exact ⟨k.width_bounds.1, k.toBits_lt x⟩

theorem scalar_word {k : Cde.Scalar} (x : k.denote) :
    Admissible (.scalar k) (k.toBits x).toUInt64 ∧ Runtime.decode k (k.toBits x).toUInt64 = x :=
  ⟨scalar_fits x, Runtime.decode_toBits k x⟩

theorem int_bits_iff {k : Cde.IntType} {x : k.denote} {v : UInt64} :
    Admissible (.scalar (.int k)) v ∧ Runtime.decode (.int k) v = x ↔
      v.toBitVec = (k.toBitVec x).setWidth 64 := by
  have pos : 0 < k.width := (Cde.Scalar.int k).width_bounds.1
  have le : k.width ≤ 64 := (Cde.Scalar.int k).width_bounds.2
  constructor
  · rintro ⟨⟨_, bound⟩, rfl⟩
    rw [nativeWidth, Cde.Scalar.width] at bound
    change v.toBitVec = (k.toBitVec ((Cde.Scalar.int k).ofBits v.toNat)).setWidth 64
    rw [k.toBitVec_ofBits]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound,
      Nat.mod_eq_of_lt (show v.toNat < 2 ^ 64 from v.toNat_lt_size)]
    rfl
  · intro eq
    have low : v.toNat = (k.toBitVec x).toNat := by
      change v.toBitVec.toNat = _
      rw [eq, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (BitVec.toNat_lt_twoPow_of_le le)]
    refine ⟨?_, ?_⟩
    · unfold Admissible
      rw [nativeWidth, low]
      exact ⟨pos, (k.toBitVec x).isLt⟩
    · change (Cde.Scalar.int k).ofBits v.toNat = x
      rw [low, ← Cde.IntType.toBits_eq, Cde.Scalar.ofBits_toBits]

/-! ## Input arrays -/

def packed (k : Cde.Scalar) (xs : Array k.denote) : List UInt8 :=
  xs.toList.flatMap fun x => Int.toBytes (k.width / 8) (k.toBits x)

section
variable {k : Cde.Scalar} {xs : Array k.denote} {addr : UInt64} {i : Nat}

theorem packed_len (l : List k.denote) :
    (l.flatMap fun x => Int.toBytes (k.width / 8) (k.toBits x)).length = l.length * (k.width / 8) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons, List.length_append, Int.toBytes_length, ih,
      List.length_cons, Nat.succ_mul, Nat.add_comm]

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
    conv =>
      lhs
      rw [split, List.flatMap_append, List.flatMap_cons, Array.getElem_toList, ← List.append_assoc]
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

theorem readable_packed {k : Cde.Scalar} {xs : Array k.denote}
    (addr : UInt64) (size : xs.size * (k.width/8) ≤ 2^64) :
    Readable (Eq ((packed k xs).At addr.toBitVec)) k xs addr := by
  intro i hi
  obtain ⟨rest, focus⟩ := packed_focus (addr := addr) hi size
  exact ⟨_, scalar_fits xs[i], Runtime.decode_toBits k xs[i], rest, by rw [k.toBits_toUInt64, focus]⟩

theorem Readable.frame {P Q : DataMem → Prop} {k : Cde.Scalar} {xs : Array k.denote} {addr : UInt64}
    (h : Readable P k xs addr) : Readable (Q ⋆ P) k xs addr := by
  intro i hi
  obtain ⟨x,ok,eq,rest,split⟩ := h i hi
  exact ⟨x,ok,eq,_,by rw [split,sep_comm_l]⟩

/-! ## Writable arrays -/

def representsArray (k : Cde.Scalar) (xs : Array k.denote) (bs : List UInt8) : Prop :=
  bs.length = xs.size * (k.width / 8) ∧
  ∀ i (hi : i < xs.size), ∃ x : UInt64, Admissible (.scalar k) x ∧ Runtime.decode k x = xs[i] ∧
    ((bs.drop (i * (k.width/8))).take (k.width/8)) = Int.toBytes (k.width/8) x.toNat

theorem packed_represents (k : Cde.Scalar) (xs : Array k.denote) : representsArray k xs (packed k xs) := by
  refine ⟨by rw [packed, packed_len, Array.length_toList], ?_⟩
  intro i hi
  refine ⟨_, scalar_fits xs[i], Runtime.decode_toBits k xs[i], ?_⟩
  have bound : i < xs.toList.length := by simpa
  have split : xs.toList = xs.toList.take i ++ xs.toList[i] :: xs.toList.drop (i+1) := by
    rw [List.getElem_cons_drop bound, List.take_append_drop]
  have len := packed_len (k := k) (xs.toList.take i)
  rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt bound)] at len
  rw [packed, k.toBits_toUInt64]
  conv => lhs; rw [split, List.flatMap_append, List.flatMap_cons, Array.getElem_toList]
  rw [drop_prefix _ _ len.symm, take_prefix _ _ (Int.toBytes_length _ _).symm]

end LeanGen.Native
