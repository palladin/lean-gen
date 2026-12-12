module

public import Kraken.AArch64.AAPCS64
public import LeanGen.Kraken.Arm

/-! A word view of Kraken's byte-addressed memory. A separating frame keeps
caller storage disjoint from scratch space, even across a sequence of writes. -/

@[expose] public section
set_option autoImplicit false

namespace LeanGen.AArch64
open Kraken.Stack Std.ExtHashMap

abbrev Words := Nat → UInt64

def Words.set (w : Words) (i : Nat) (x : UInt64) : Words :=
  fun j => if j = i then x else w j

def wordAddr (base : BitVec 64) (i : Nat) := base + BitVec.ofNat 64 (i * 8)

/-- An exact range of consecutive words, with no constraint on the function
outside the range. -/
def cells (base : BitVec 64) (w : Words) : Nat → DataMem → Prop
  | 0 => emp
  | n+1 => Eq ((w n).At (wordAddr base n)) ⋆ cells base w n

variable {base : BitVec 64} {n i : Nat} {w : Words} {m : DataMem} {R : DataMem → Prop}

theorem cells_congr {w' : Words} (h : ∀ i < n, w i = w' i) :
    cells base w n = cells base w' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cells, cells, h n (Nat.lt_succ_self _), ih (fun i hi => h i (by omega))]

/-- Isolate a cell once. The rest of the footprint is independent of its value. -/
theorem cells_focus (base : BitVec 64) (w : Words) (i : Nat) (hi : i < n) :
    ∃ rest : DataMem → Prop, ∀ x : UInt64,
      cells base (w.set i x) n = Eq (x.At (wordAddr base i)) ⋆ rest := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn : i = n
    · subst i
      refine ⟨cells base w n, fun x => ?_⟩
      rw [cells, cells_congr (w := w.set n x) (w' := w) (n := n)
        (fun j hj => by simp [Words.set, Nat.ne_of_lt hj])]
      simp [Words.set]
    · obtain ⟨rest, hrest⟩ := ih (by omega)
      refine ⟨Eq ((w n).At (wordAddr base n)) ⋆ rest, fun x => ?_⟩
      rw [cells, hrest, sep_comm_l, show w.set i x n = w n by simp [Words.set, Ne.symm hn]]

private theorem split_cells (h : n * 8 + 8 ≤ 2 ^ 64) :
    Owned (n * 8 + 8) base = Owned 8 (wordAddr base n) ⋆ Owned (n * 8) base := by
  rw [Owned.split _ _ _ (by omega), sep_comm]
  rfl

theorem cells_owned (hn : n * 8 ≤ 2 ^ 64) (hm : m =⋆ cells base w n ⋆ R) :
    m =⋆ Owned (n * 8) base ⋆ R := by
  induction n generalizing R with
  | zero => simpa [cells] using hm
  | succ n ih =>
    rw [Nat.succ_mul, split_cells (by omega), sep_assoc, sep_comm_l]
    rw [cells, sep_assoc, sep_comm_l] at hm
    exact ih (by omega) ((sep_mono (fun _ hx => hx)
      (fun _ h => Owned.intro h (UInt64.toBytes_length _))) hm)

theorem cells_of_owned (hn : n * 8 ≤ 2 ^ 64) (hm : m =⋆ Owned (n * 8) base ⋆ R) :
    ∃ w, m =⋆ cells base w n ⋆ R := by
  induction n generalizing R with
  | zero => exact ⟨fun _ => 0, by simpa [cells] using hm⟩
  | succ n ih =>
    rw [Nat.succ_mul, split_cells (by omega), sep_assoc] at hm
    obtain ⟨bs, hl, hbs⟩ := Owned.elim hm
    rw [sep_comm_l] at hbs
    obtain ⟨w, hw⟩ := ih (by omega) hbs
    refine ⟨w.set n (UInt64.ofBytes bs), ?_⟩
    rw [cells, sep_assoc, sep_comm_l,
      cells_congr (w := w.set n _) (w' := w) (n := n)
        (fun j hj => by simp [Words.set, Nat.ne_of_lt hj])]
    simp only [Words.set, ↓reduceIte, UInt64.At, UInt64.toBytes_ofBytes _ (Nat.le_of_eq hl.symm),
      List.take_of_length_le (Nat.le_of_eq hl)]
    exact hw

theorem cells_load_store (hi : i < n) (hm : m =⋆ cells base w n ⋆ R) :
    (Mem.loadInt m (wordAddr base i) 8 = some (Int.ofBytes (w i).toBytes)) ∧
    ∀ x : UInt64, Mem.storeInt m (wordAddr base i) 8 x.toBitVec.toInt =⋆
      cells base (w.set i x) n ⋆ R := by
  obtain ⟨rest, hrest⟩ := cells_focus base w i hi
  have heq : w.set i (w i) = w := by funext j; by_cases h : j = i <;> simp [Words.set, h]
  have hw := hrest (w i)
  rw [heq] at hw
  rw [hw, sep_assoc] at hm
  refine ⟨Mem.loadInt_sep _ _ _ _ _ hm (UInt64.toBytes_length _) (by decide), fun x => ?_⟩
  rw [hrest, sep_assoc]
  exact Mem.storeInt_sep _ _ _ _ _ ⟨hm, UInt64.toBytes_length _⟩ _

end LeanGen.AArch64
