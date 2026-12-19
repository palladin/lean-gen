import VerifiedCC.Proof.CStep.Mem
import LeanGen.VerifiedCCde.Preservation.CountedEntry
import LeanGen.VerifiedCCde.Preservation.ArrayWrite

/-! Preservation of VerifiedCC's allocation invariant. Recorded comparisons
only refer to existing block identifiers. This lets a loop allocate fresh
locals on every visit, without assuming an oracle for later executions. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open VerifiedCC.Proof.CStep
open VerifiedCC.Spike (AByte)

structure ReadyMemory (m : Mem) : Prop extends MInv m where
  prior : ∀ c ∈ m.constraints, ∀ p q : Nat → Nat, (∀ b, b < m.next → p b = q b) →
    Mem.locOf p c.p = Mem.locOf q c.p ∧ Mem.locOf p c.q = Mem.locOf q c.q

variable {m : Mem} {f : Store} {k : Cde.Scalar} {v : LocalVar} {b n off : Nat} {bs : List AByte}

theorem ReadyMemory.alloc (h : ReadyMemory m) {size align : Nat} {rl : Bool}
    (hal : 0 < align) (fit : align + size ≤ Mem.addrBound) :
    ReadyMemory (m.alloc size align [] (.object true) (regLike := rl)).1 := by
  obtain ⟨pl, hc⟩ := h.consistent
  refine ⟨(alloc_pres ?_ h.toMInv).1, ?_⟩
  · obtain ⟨p,hp,_⟩ := alloc_consistent (vr := []) (k := .object true) (o := .unit)
      (rl := rl) hc h.bounded hal fit (fun c mem x =>
        h.prior c mem _ _ fun b lt => ite_eq_right (Nat.ne_of_lt lt))
    exact ⟨p,hp⟩
  · intro c mem p q eq
    exact h.prior c mem p q fun b lt => eq b (Nat.lt_succ_of_lt lt)

theorem ReadyMemory.reserve (h : ReadyMemory f.mem) (v : LocalVar) (k : Cde.Scalar) :
    ReadyMemory (Preservation.reserve f v k).mem := by
  apply h.alloc (bytes_pos k)
  cases k with
  | int i => cases i <;> decide
  | _ => decide

theorem ReadyMemory.room (h : ReadyMemory f.mem) (v : LocalVar) (k : Cde.Scalar) : Room f v k :=
  (h.reserve v k).consistent

theorem ReadyMemory.change (h : ReadyMemory m) (b off : Nat) (bs : List AByte) :
    ReadyMemory (writeBytes m b off bs) := by
  unfold writeBytes
  split
  · exact h
  · rename_i blk hb
    exact ⟨(pres_update (blk' := Mem.setBytes blk off bs) hb ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl h.toMInv).1,h.prior⟩

theorem Store.write_mem {x : Int} :
    (f.write b n x).mem = writeBytes f.mem b 0 ((bytesOfInt n x).map AByte.int) := by
  simp only [Store.write, storeMem, writeBytes]
  cases f.mem.blocks b <;> rfl

theorem ReadyMemory.write (h : ReadyMemory f.mem) (b n : Nat) (x : Int) :
    ReadyMemory (f.write b n x).mem := by
  rw [Store.write_mem]
  apply h.change

theorem ReadyMemory.free (h : ReadyMemory f.mem) (live : f.mem.isAlive b) :
    ReadyMemory (f.release [b]).mem := by
  obtain ⟨blk, hb, alive⟩ := live
  simp only [Store.release, Mem.freeAll, hb]
  exact ⟨(free_pres h.toMInv hb alive).1,h.prior⟩

@[simp] theorem writeBytes_next : (writeBytes m b off bs).next = m.next := by
  unfold writeBytes
  split <;> rfl

@[simp] theorem Store.write_next {x : Int} : (f.write b n x).mem.next = f.mem.next := by
  rw [Store.write_mem, writeBytes_next]

@[simp] theorem Store.release_next {ids : List Nat} : (f.release ids).mem.next = f.mem.next := by
  unfold Store.release
  suffices ∀ m : Mem, (m.freeAll ids).next = m.next from this _
  induction ids with
  | nil => exact fun _ => rfl
  | cons d ids ih =>
    intro m
    rw [Mem.freeAll]
    split <;> exact ih _

theorem Slot.live {w : World} {al : Nat} (h : Slot w f v b n al) : f.mem.isAlive b := by
  obtain ⟨blk, hb, ok⟩ := h.cell
  exact ⟨blk, hb, ok.2.1⟩

end LeanGen.VerifiedCCde.Preservation
