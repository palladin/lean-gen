import LeanGen.Kraken.Preservation.Sound

/-! Relating a borrowed, packed input buffer to an arbitrary writable kernel.
The postcondition decodes each scalar separately, allowing the same floating
value to have multiple representations. -/

set_option autoImplicit false
namespace LeanGen.AArch64.Preservation
open Std.ExtHashMap

variable {k : Cde.Scalar} {xs : Array k.denote} {n i : Nat} {w : Words}

def representsArray (k : Cde.Scalar) (xs : Array k.denote) (bs : List UInt8) : Prop :=
  bs.length = xs.size * (k.width / 8) ∧
  ∀ i (hi : i < xs.size), ∃ x : UInt64, Admissible (.scalar k) x ∧ Runtime.decode k x = xs[i] ∧
    ((bs.drop (i * (k.width/8))).take (k.width/8)) = Int.toBytes (k.width/8) x.toNat

theorem packed_represents (k : Cde.Scalar) (xs : Array k.denote) : representsArray k xs (packed k xs) := by
  refine ⟨by rw [packed, packed_len, Array.length_toList], ?_⟩
  intro i hi
  have fit : k.toBits xs[i] < UInt64.size :=
    Nat.lt_of_lt_of_le (k.toBits_lt _) (Nat.pow_le_pow_right (by decide) (scalarWidth k).2)
  refine ⟨_,scalar_fits xs[i], ?_, ?_⟩
  · rw [Runtime.decode, Nat.toUInt64, UInt64.toNat_ofNat_of_lt' fit, Cde.Scalar.ofBits_toBits]
  have bound : i < xs.toList.length := by simpa
  have split : xs.toList = xs.toList.take i ++ xs.toList[i] :: xs.toList.drop (i+1) := by
    rw [List.getElem_cons_drop bound, List.take_append_drop]
  have len := packed_len (k := k) (xs.toList.take i)
  rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt bound)] at len
  rw [packed, Nat.toUInt64, UInt64.toNat_ofNat_of_lt' fit]
  conv => lhs; rw [split, List.flatMap_append, List.flatMap_cons, Array.getElem_toList]
  rw [drop_prefix _ _ len.symm, take_prefix _ _ (Int.toBytes_length _ _).symm]

def fillWord (xs : List UInt8) (i : Nat) : UInt64 :=
  UInt64.ofBytes (List.ofFn fun j : Fin 8 => xs[i*8+j.val]?.getD 0)

def fillBuffer (xs : List UInt8) : Words := fun i => fillWord xs (i - 8192)

set_option maxRecDepth 4096 in
theorem fillBuffer_bytes (xs : List UInt8) :
    packet (fillBuffer xs) bufferStart xs.length = xs := by
  apply List.ext_getElem
  · exact packet_length
  intro i hi h
  have full : (fillBuffer xs ((bufferStart+i)/8)).toBytes =
      List.ofFn (fun j : Fin 8 => xs[((bufferStart+i)/8-8192)*8+j.val]?.getD 0) := by
    rw [fillBuffer,fillWord,UInt64.toBytes_ofBytes _ (by simp),List.take_of_length_le (by simp)]
  simp only [packet, Words.bytes, List.getElem_ofFn, full,
    show ((bufferStart+i)/8-8192)*8 + (bufferStart+i)%8 = i by unfold bufferStart; omega,
    List.getElem?_eq_getElem h, Option.getD_some]

theorem packet_slice {len : Nat} (hi : i+n ≤ len) (fit : i%8+n ≤ 8) :
    ((packet w bufferStart len).drop i).take n = localBytes w (bufferStart+i) n := by
  have f : (bufferStart+i)%8+n ≤ 8 := by unfold bufferStart; omega
  have split : packet w bufferStart len =
      packet w bufferStart i ++ (packet w (bufferStart+i) n ++
        packet w (bufferStart+i+n) (len-(i+n))) := by
    conv => lhs; rw [show len = i+(n+(len-(i+n))) by omega,packet_append,packet_append]
  rw [split,drop_prefix _ _ packet_length.symm,take_prefix _ _ packet_length.symm, packet_local _ f]

open Cde (Ty Dim)

theorem array_storage {env : Dim.Env} {dim : Dim} {g : World} {ys : Vector k.denote (dim.eval env)}
    {len : Nat} (size : len = dim.eval env * (k.width/8)) :
    Stored env g w (.array dim (.scalar k)) ys bufferStart ↔
      representsArray k ys.toArray (packet w bufferStart len) := by
  have step : extent env (.scalar k) = k.width/8 := by
    simp [extent, cellCount, leafType, nativeType, LeanGen.Native.NativeType.bytes]
  have width : Width (k.width/8) := leaf_width (.scalar k)
  have read (i : Nat) (hi : i < dim.eval env) :
      ((packet w bufferStart len).drop (i * (k.width / 8))).take (k.width/8) =
        localBytes w (bufferStart + i * (k.width/8)) (k.width/8) := by
    apply packet_slice
    · rw [size, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
    · apply width.fit; simp
  constructor
  · intro h
    refine ⟨by rw [packet_length,Vector.size_toArray,size], ?_⟩
    intro i hi
    have lt : i < dim.eval env := by simpa using hi
    obtain ⟨v, ⟨ad,eq⟩, enc⟩ := h ⟨i,lt⟩
    refine ⟨v, ad, eq, ?_⟩
    rw [read i lt]
    unfold Encoded at enc
    rw [step,storeValue_bytes] at enc
    exact enc
  · intro h
    rw [Stored]
    intro i
    obtain ⟨v, ad, eq, enc⟩ := h.2 i.val (by simp)
    refine ⟨v, ⟨ad,eq⟩, ?_⟩
    rw [read i.val i.isLt] at enc
    unfold Encoded
    rw [step,storeValue_bytes]
    exact enc

end LeanGen.AArch64.Preservation
