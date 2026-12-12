import LeanGen.Kraken.Preservation.Stable

/-! Partial stack writes preserve disjoint cells, including neighbours sharing the same word. -/

set_option autoImplicit false
namespace LeanGen.AArch64
namespace Preservation

open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)
open AArch64Cde (kernelOperations operand expressionAction statementAction resultAction)

variable {env : Dim.Env} {R S : Relation env} {g : World} {s u z : BuildState} {w : Words}
    {σ : Region} {t : Ty} {d : MachineData}

open Std.ExtHashMap

variable {off n : Nat} {w' : Words} {v : UInt64}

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

/-- Isolate a byte range in a stack word. The same remaining memory
works for borrowing the range in a call and for writing a new value. -/
theorem stack_cell {c : Activation} (within : off / 8 < c.capacity) (fit : off%8+n ≤ 8) :
    ∃ tail, cells c.frame.start w c.frame.count =
      Eq ((localBytes w off n).At (c.sp + off.toUInt64).toBitVec) ⋆ tail ∧
    ∀ x : Int, cells c.frame.start (patch w off n x) c.frame.count =
      Eq ((Int.toBytes n x).At (c.sp + off.toUInt64).toBitVec) ⋆ tail := by
  let i := off/8
  let addr := wordAddr c.frame.start i
  let l := (w i).toBytes.take (off%8)
  let r := (w i).toBytes.drop (off%8+n)
  let bytes := localBytes w off n
  have ll : l.length = off%8 := by simp only [l, List.length_take, UInt64.toBytes_length]; omega
  have rl : r.length = 8 - (off%8+n) := by simp [r, UInt64.toBytes_length]
  have len : bytes.length = n := localBytes_length w fit
  have addrEq : addr + BitVec.ofNat 64 l.length = (c.sp + off.toUInt64).toBitVec := by
    change c.sp.toBitVec + BitVec.ofNat 64 (off/8*8) + _ = c.sp.toBitVec + BitVec.ofNat 64 off
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ll, show off/8*8 + off%8 = off by omega]
  obtain ⟨rest, focus⟩ := cells_focus c.frame.start w i
    (show i < c.frame.count from Nat.lt_trans within (Nat.lt_add_of_pos_right (by decide)))
  let other := Eq (l.At addr) ⋆ Eq (r.At (addr + BitVec.ofNat 64 (l.length+n)))
  have split (b : List UInt8) (size : b.length = n) :
      Eq ((l ++ b ++ r).At addr) = Eq (b.At (c.sp + off.toUInt64).toBitVec) ⋆ other := by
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

theorem slice_access {c : Activation} {m : DataMem} (within : off / 8 < c.capacity)
    (fit : off%8+n ≤ 8) (held : c.frame.holds w m) :
    Mem.loadInt m (c.sp + off.toUInt64).toBitVec n = some (Int.ofBytes (localBytes w off n)) ∧
    ∀ x : Int, c.frame.holds (patch w off n x) (Mem.storeInt m (c.sp + off.toUInt64).toBitVec n x) := by
  obtain ⟨tail,before,after⟩ := stack_cell (w := w) within fit
  have len := localBytes_length w fit
  unfold Frame.holds at held
  rw [before, sep_assoc] at held
  refine ⟨Mem.loadInt_sep _ _ _ _ _ held len (by omega), ?_⟩
  intro x
  unfold Frame.holds
  have preserved := c.frame.borrow.kept (w := w) (v := patch w off n x)
    (fun j hj => patch_same (by have := c.space; omega))
  rw [after, Borrow.separate, preserved, ← Borrow.separate, sep_assoc]
  exact Mem.storeInt_sep _ _ _ _ _ ⟨held,len⟩ x

end Preservation
end LeanGen.AArch64
