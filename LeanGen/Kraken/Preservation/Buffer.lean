import LeanGen.Kraken.Preservation.Bytes

/-! A borrowed byte range shares the word representation used for lexical
locals. Only its actual bytes belong to the call, including a partial last word. -/

set_option autoImplicit false

namespace LeanGen.AArch64.Preservation
open Std.ExtHashMap

variable {off n : Nat} {w v : Words}

abbrev packet := Words.bytes

theorem packet_length : (packet w off n).length = n := List.length_ofFn

theorem packet_append (w : Words) (off n m : Nat) :
    packet w off (n+m) = packet w off n ++ packet w (off+n) m := by
  apply List.ext_getElem
  · rw [List.length_append,packet_length,packet_length,packet_length]
  intro j hj bound
  by_cases lt : j < n
  · rw [List.getElem_append_left (by rw [packet_length]; exact lt)]
    simp only [packet, Words.bytes, List.getElem_ofFn]
  · rw [List.getElem_append_right (by rw [packet_length]; omega)]
    simp only [packet, Words.bytes, List.getElem_ofFn, List.length_ofFn,
      show off+n+(j-n) = off+j by omega]

theorem packet_local (w : Words) (fit : off%8+n ≤ 8) :
    packet w off n = localBytes w off n := by
  apply List.ext_getElem
  · rw [packet_length]
    simp only [localBytes, List.length_take, List.length_drop, UInt64.toBytes_length]
    omega
  intro j hj _
  rw [packet_length] at hj
  simp only [packet, Words.bytes, List.getElem_ofFn, localBytes, List.getElem_take, List.getElem_drop,
    show (off+j)/8 = off/8 by omega, show (off+j)%8 = off%8+j by omega]

theorem Outside.packet_eq {i m : Nat} (h : Outside w v off n)
    (sep : i+m ≤ off ∨ off+n ≤ i) : packet v i m = packet w i m := by
  induction m with
  | zero => simp [packet,Words.bytes]
  | succ m ih =>
    rw [packet_append, packet_append w, ih (by omega),
      packet_local _ (by omega : (i+m)%8+1 ≤ 8), packet_local w (by omega : (i+m)%8+1 ≤ 8),
      h _ _ (by omega)]

theorem borrow_access {c : Activation} {m : DataMem} (lo : bufferStart ≤ off)
    (hi : off+n ≤ bufferStart + c.borrow.size) (fit : off%8+n ≤ 8) (held : c.frame.holds w m) :
    Mem.loadInt m (c.address off).toBitVec n = some (Int.ofBytes (localBytes w off n)) ∧
    ∀ x : Int, c.frame.holds (patch w off n x) (Mem.storeInt m (c.address off).toBitVec n x) := by
  let i := off-bufferStart
  let j := c.borrow.size - (i+n)
  let l := packet w bufferStart i
  let r := packet w (off+n) j
  let addr := c.borrow.ptr.toBitVec
  have ll : l.length = i := packet_length
  have rl : r.length = j := packet_length
  have len : (localBytes w off n).length = n := by rw [← packet_local _ fit,packet_length]
  have span : i+n+j = c.borrow.size := by unfold i j; omega
  have atOff : bufferStart+i = off := by unfold i; omega
  have start : addr + BitVec.ofNat 64 l.length = (c.address off).toBitVec := by
    rw [Activation.address, ite_eq_right (by omega), UInt64.toBitVec_add, ll]; rfl
  let other := Eq (l.At addr) ⋆ Eq (r.At (addr + BitVec.ofNat 64 (l.length+n)))
  have split (b : List UInt8) (size : b.length = n) :
      Eq ((l ++ b ++ r).At addr) = Eq (b.At (c.address off).toBitVec) ⋆ other := by
    rw [focus_bytes (by have := c.borrow.fits; omega), start, size]
  have decomp (v : Words) : packet v bufferStart c.borrow.size =
      packet v bufferStart i ++ localBytes v off n ++ packet v (off+n) j := by
    rw [← span,packet_append, packet_append, ← Nat.add_assoc,atOff, packet_local v fit]
  change m =⋆ cells c.frame.start w c.frame.count ⋆ c.borrow.attach w c.caller at held
  have prior : c.borrow.part w = Eq ((localBytes w off n).At (c.address off).toBitVec) ⋆ other := by
    change Eq ((packet w bufferStart c.borrow.size).At addr) = _
    rw [decomp]
    exact split _ len
  rw [Borrow.separate, prior, sep_assoc, sep_comm_l] at held
  refine ⟨Mem.loadInt_sep _ _ _ _ _ held len (by omega), ?_⟩
  intro x
  have keep := patch_outside w x fit
  have next : c.borrow.part (patch w off n x) =
      Eq ((Int.toBytes n x).At (c.address off).toBitVec) ⋆ other := by
    change Eq ((packet (patch w off n x) bufferStart c.borrow.size).At addr) = _
    rw [decomp,keep.packet_eq (by omega),keep.packet_eq (by omega),patch_here w x fit]
    exact split _ (Int.toBytes_length ..)
  have same : cells c.frame.start (patch w off n x) c.frame.count =
      cells c.frame.start w c.frame.count :=
    cells_congr fun j hj => patch_same (by have := c.frame.bounded; unfold bufferStart at lo; omega)
  change _ =⋆ cells c.frame.start _ c.frame.count ⋆ c.borrow.attach _ c.caller
  rw [same, Borrow.separate, next, sep_assoc, sep_comm_l]
  exact Mem.storeInt_sep _ _ _ _ _ ⟨held,len⟩ x

theorem range_access {c : Activation} {m : DataMem} (within : Fits c off n)
    (positive : 0 < n) (fit : off%8+n ≤ 8) (held : c.frame.holds w m) :
    Mem.loadInt m (c.address off).toBitVec n = some (Int.ofBytes (localBytes w off n)) ∧
    ∀ x : Int, c.frame.holds (patch w off n x) (Mem.storeInt m (c.address off).toBitVec n x) := by
  rcases within with stack | ⟨lo,hi⟩
  · rw [Activation.address, ite_eq_left (by have := c.space; unfold bufferStart; omega)]
    exact slice_access (by omega) fit held
  · exact borrow_access lo hi fit held

end LeanGen.AArch64.Preservation
