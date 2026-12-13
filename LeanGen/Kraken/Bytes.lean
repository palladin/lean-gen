import LeanGen.Kraken.Memory

/-! Packed little-endian writes and the separation proofs shared by both ABIs.
A legal access lies in one word. The caller's range may end in a partial word. -/

set_option autoImplicit false

namespace LeanGen.Native
open Std.ExtHashMap

variable {off n : Nat} {w v : Words}

/-- Packed local cells are little-endian. The supported byte widths divide
eight, so no leaf value straddles two stack words. -/
def localBytes (w : Words) (off width : Nat) : List UInt8 :=
  ((w (off/8)).toBytes.drop (off%8)).take width

def storeValue (width : Nat) (v : UInt64) := (v.toBitVec.setWidth (8*width)).toInt

def Encoded (w : Words) (off width : Nat) (v : UInt64) : Prop :=
  localBytes w off width = Int.toBytes width (storeValue width v)

theorem storeValue_bytes (n : Nat) (v : UInt64) :
    Int.toBytes n (storeValue n v) = Int.toBytes n v.toNat := by
  rw [← Int.toBytes_emod, ← Int.toBytes_emod n (↑v.toNat : Int)]
  unfold storeValue Int.take
  rw [BitVec.toInt_setWidth, show (2 : Int)^(8*n) = ↑((2 : Nat)^(8*n)) by simp, Int.bmod_emod]
  rfl

theorem load_value (n : Nat) (v : UInt64) :
    BitVec.ofInt (8*n) (Int.ofBytes (Int.toBytes n (storeValue n v))) = v.toBitVec.setWidth (8*n) :=
  BitVec.ofInt_ofBytes_toBytes _ _ rfl _

private theorem take_bytes {n m : Nat} (le : n ≤ m) (v : Int) :
    (Int.toBytes m v).take n = Int.toBytes n v := by
  induction n generalizing m v with
  | zero => rfl
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m => simp [Int.toBytes, ih (Nat.le_of_succ_le_succ le)]

/-- A narrow field reads the low bytes of the word written by the initializer. -/
theorem Encoded.narrow {v : UInt64} (h : Encoded w off 8 v) (le : n ≤ 8) :
    Encoded w off n v := by
  unfold Encoded localBytes at *
  rw [storeValue_bytes] at h ⊢
  have eq := congrArg (List.take n) h
  simpa only [List.take_take, Nat.min_eq_left le, Nat.min_eq_right le, take_bytes le] using eq

def patch (w : Words) (off n : Nat) (x : Int) : Words :=
  let word := (w (off/8)).toBytes
  w.set (off/8) (UInt64.ofBytes (word.take (off%8) ++ Int.toBytes n x ++ word.drop (off%8+n)))

theorem patch_same {i : Nat} {x : Int} (ne : i ≠ off/8) : patch w off n x i = w i :=
  ite_eq_right ne

theorem patch_bytes (x : Int) (fit : off%8+n ≤ 8) :
    (patch w off n x (off/8)).toBytes =
      (w (off/8)).toBytes.take (off%8) ++ Int.toBytes n x ++ (w (off/8)).toBytes.drop (off%8+n) := by
  simp only [patch, Words.set, ↓reduceIte]
  have len : ((w (off/8)).toBytes.take (off%8) ++ Int.toBytes n x ++
      (w (off/8)).toBytes.drop (off%8+n)).length = 8 := by
    simp only [List.length_append, List.length_take, List.length_drop, UInt64.toBytes_length,
      Int.toBytes_length]
    omega
  rw [UInt64.toBytes_ofBytes _ (Nat.le_of_eq len.symm), List.take_of_length_le (Nat.le_of_eq len)]

theorem drop_prefix (a b : List UInt8) {i : Nat} (h : i = a.length) :
    (a ++ b).drop i = b := by rw [h, List.drop_left]

theorem take_prefix (a b : List UInt8) {i : Nat} (h : i = a.length) :
    (a ++ b).take i = a := by rw [h, List.take_left]

theorem patch_here (w : Words) (x : Int) (fit : off%8+n ≤ 8) :
    localBytes (patch w off n x) off n = Int.toBytes n x := by
  rw [localBytes, patch_bytes x fit, List.append_assoc, drop_prefix _ _ (by
    simp only [List.length_take, UInt64.toBytes_length]; omega)]
  exact take_prefix _ _ (Int.toBytes_length _ _).symm

def Outside (w w' : Words) (off n : Nat) : Prop :=
  ∀ i j, i+j ≤ off ∨ off+n ≤ i → localBytes w' i j = localBytes w i j

theorem patch_outside (w : Words) (x : Int) (fit : off%8+n ≤ 8) :
    Outside w (patch w off n x) off n := by
  intro i j disj
  unfold localBytes
  by_cases eq : i/8 = off/8
  · rw [eq, patch_bytes x fit]
    rcases disj with before | after
    · rw [List.take_drop, List.take_drop, List.append_assoc,
        List.take_append_of_le_length (by simp only [List.length_take, UInt64.toBytes_length]; omega),
        List.take_take, Nat.min_eq_left (by omega)]
    · have h : i % 8 = off % 8 + n + (i % 8 - (off%8+n)) := by omega
      rw [h, ← List.drop_drop, drop_prefix _ _ (by
        simp only [List.length_append, List.length_take, UInt64.toBytes_length, Int.toBytes_length]; omega),
        List.drop_drop]
  · rw [patch_same eq]

theorem splice_at (bs : List UInt8) (pos n : Nat) :
    bs.take pos ++ (bs.drop pos).take n ++ bs.drop (pos+n) = bs := by
  rw [← List.take_add, List.take_append_drop]

theorem localBytes_length (w : Words) (fit : off%8+n ≤ 8) : (localBytes w off n).length = n := by
  simp only [localBytes, List.length_take, List.length_drop, UInt64.toBytes_length]
  omega

theorem focus_bytes {a : BitVec 64} {l x r : List UInt8} (h : l.length + x.length + r.length ≤ 2^64) :
    Eq ((l ++ x ++ r).At a) =
      Eq (x.At (a + BitVec.ofNat 64 l.length)) ⋆
        (Eq (l.At a) ⋆ Eq (r.At (a + BitVec.ofNat 64 (l.length+x.length)))) := by
  rw [Mem.At_append_sep _ _ _ (by rw [List.length_append]; exact h),
    Mem.At_append_sep _ _ _ (by omega), List.length_append, sep_assoc, sep_comm_l]

/-! ## The borrowed byte range -/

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

theorem packet_slice {i len : Nat} (hi : i+n ≤ len) (fit : i%8+n ≤ 8) :
    ((packet w bufferStart len).drop i).take n = localBytes w (bufferStart+i) n := by
  have f : (bufferStart+i)%8+n ≤ 8 := by unfold bufferStart; omega
  have split : packet w bufferStart len =
      packet w bufferStart i ++ (packet w (bufferStart+i) n ++
        packet w (bufferStart+i+n) (len-(i+n))) := by
    conv => lhs; rw [show len = i+(n+(len-(i+n))) by omega,packet_append,packet_append]
  rw [split,drop_prefix _ _ packet_length.symm,take_prefix _ _ packet_length.symm, packet_local _ f]

/-! ## Memory access -/

variable {f : Storage}

/-- Isolate a byte range in a stack word. The same remaining memory
works for borrowing the range in a call and for writing a new value. -/
theorem Storage.stack_cell (within : off / 8 < f.count) (fit : off%8+n ≤ 8) :
    ∃ tail, cells f.start w f.count =
      Eq ((localBytes w off n).At (f.start + BitVec.ofNat 64 off)) ⋆ tail ∧
    ∀ x : Int, cells f.start (patch w off n x) f.count =
      Eq ((Int.toBytes n x).At (f.start + BitVec.ofNat 64 off)) ⋆ tail := by
  let i := off/8
  let addr := wordAddr f.start i
  let l := (w i).toBytes.take (off%8)
  let r := (w i).toBytes.drop (off%8+n)
  let bytes := localBytes w off n
  have ll : l.length = off%8 := by simp only [l, List.length_take, UInt64.toBytes_length]; omega
  have rl : r.length = 8 - (off%8+n) := by simp [r, UInt64.toBytes_length]
  have len : bytes.length = n := localBytes_length w fit
  have addrEq : addr + BitVec.ofNat 64 l.length = (f.start + BitVec.ofNat 64 off) := by
    unfold addr wordAddr i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ll, show off/8*8 + off%8 = off by omega]
  obtain ⟨rest, focus⟩ := cells_focus f.start w i (show i < f.count from within)
  let other := Eq (l.At addr) ⋆ Eq (r.At (addr + BitVec.ofNat 64 (l.length+n)))
  have split (b : List UInt8) (size : b.length = n) :
      Eq ((l ++ b ++ r).At addr) = Eq (b.At (f.start + BitVec.ofNat 64 off)) ⋆ other := by
    rw [focus_bytes (by omega), addrEq, size]
  have before := focus (w i)
  have heq : w.set i (w i) = w := by funext j; by_cases eq : j = i <;> simp [Words.set, eq]
  have old : (w i).toBytes = l ++ bytes ++ r := (splice_at _ _ _).symm
  rw [heq, UInt64.At, old, split bytes len] at before
  rw [sep_assoc] at before
  refine ⟨_,before,?_⟩
  intro x
  have after := focus (patch w off n x i)
  have heq : w.set i (patch w off n x i) = patch w off n x := by
    funext j
    by_cases h : j = i
    · simp [Words.set, h]
    · exact (ite_eq_right h).trans (patch_same h).symm
  have new : (patch w off n x i).toBytes = l ++ Int.toBytes n x ++ r := patch_bytes x fit
  rw [heq, UInt64.At, new, split _ (Int.toBytes_length _ _)] at after
  rw [sep_assoc] at after
  exact after

theorem Storage.slice_access {m : DataMem} (within : off / 8 < f.count)
    (fit : off%8+n ≤ 8) (held : f.holds w m) :
    Mem.loadInt m (f.start + BitVec.ofNat 64 off) n = some (Int.ofBytes (localBytes w off n)) ∧
    ∀ x : Int, f.holds (patch w off n x) (Mem.storeInt m (f.start + BitVec.ofNat 64 off) n x) := by
  obtain ⟨tail,before,after⟩ := Storage.stack_cell (w := w) (f := f) within fit
  have len := localBytes_length w fit
  unfold Storage.holds at held
  rw [before, sep_assoc] at held
  refine ⟨Mem.loadInt_sep _ _ _ _ _ held len (by omega), ?_⟩
  intro x
  unfold Storage.holds
  have preserved := f.borrow.kept (w := w) (v := patch w off n x)
    (fun j hj => patch_same (by have := f.bounded; omega))
  rw [after, Borrow.separate, preserved, ← Borrow.separate, sep_assoc]
  exact Mem.storeInt_sep _ _ _ _ _ ⟨held,len⟩ x

theorem Storage.borrow_access {m : DataMem} (lo : bufferStart ≤ off)
    (hi : off+n ≤ bufferStart + f.borrow.size) (fit : off%8+n ≤ 8) (held : f.holds w m) :
    Mem.loadInt m (f.borrow.ptr + (off - bufferStart).toUInt64).toBitVec n =
      some (Int.ofBytes (localBytes w off n)) ∧
    ∀ x : Int, f.holds (patch w off n x)
      (Mem.storeInt m (f.borrow.ptr + (off - bufferStart).toUInt64).toBitVec n x) := by
  let i := off - bufferStart
  let target := (f.borrow.ptr + i.toUInt64).toBitVec
  let j := f.borrow.size - (i+n)
  let l := packet w bufferStart i
  let r := packet w (off+n) j
  let addr := f.borrow.ptr.toBitVec
  have ll : l.length = i := packet_length
  have rl : r.length = j := packet_length
  have len : (localBytes w off n).length = n := localBytes_length w fit
  have span : i+n+j = f.borrow.size := by unfold i j; omega
  have atOff : bufferStart+i = off := by unfold i; omega
  have start : addr + BitVec.ofNat 64 l.length = target := by
    unfold target
    rw [UInt64.toBitVec_add, ll]
    rfl
  let other := Eq (l.At addr) ⋆ Eq (r.At (addr + BitVec.ofNat 64 (l.length+n)))
  have split (b : List UInt8) (size : b.length = n) :
      Eq ((l ++ b ++ r).At addr) = Eq (b.At target) ⋆ other := by
    rw [focus_bytes (by have := f.borrow.fits; omega), start, size]
  have decomp (v : Words) : packet v bufferStart f.borrow.size =
      packet v bufferStart i ++ localBytes v off n ++ packet v (off+n) j := by
    rw [← span, packet_append, packet_append, ← Nat.add_assoc, atOff, packet_local v fit]
  change m =⋆ cells f.start w f.count ⋆ f.borrow.attach w f.caller at held
  have prior : f.borrow.part w = Eq ((localBytes w off n).At target) ⋆ other := by
    change Eq ((packet w bufferStart f.borrow.size).At addr) = _
    rw [decomp]
    exact split _ len
  rw [Borrow.separate, prior, sep_assoc, sep_comm_l] at held
  refine ⟨Mem.loadInt_sep _ _ _ _ _ held len (by omega), ?_⟩
  intro x
  have keep := patch_outside w x fit
  have next : f.borrow.part (patch w off n x) =
      Eq ((Int.toBytes n x).At target) ⋆ other := by
    change Eq ((packet (patch w off n x) bufferStart f.borrow.size).At addr) = _
    rw [decomp, keep.packet_eq (by omega), keep.packet_eq (by omega), patch_here w x fit]
    exact split _ (Int.toBytes_length ..)
  have same : cells f.start (patch w off n x) f.count =
      cells f.start w f.count :=
    cells_congr fun j hj => patch_same (by have := f.bounded; unfold bufferStart at lo; omega)
  change _ =⋆ cells f.start _ f.count ⋆ f.borrow.attach _ f.caller
  rw [same, Borrow.separate, next, sep_assoc, sep_comm_l]
  exact Mem.storeInt_sep _ _ _ _ _ ⟨held,len⟩ x

end LeanGen.Native
