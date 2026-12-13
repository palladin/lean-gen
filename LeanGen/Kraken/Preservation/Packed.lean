import LeanGen.Kraken.Preservation.Sound

/-! Relating a borrowed, packed input buffer to an arbitrary writable kernel.
The postcondition decodes each scalar separately, allowing the same floating
value to have multiple representations. -/

set_option autoImplicit false
namespace LeanGen.AArch64.Preservation
open Cde (Ty Dim)

export LeanGen.Native (representsArray packed_represents fillWord fillBuffer fillBuffer_bytes packet_slice)

variable {k : Cde.Scalar} {w : Words}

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
