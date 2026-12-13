import LeanGen.Kraken.Preservation.Stable

/-! Connect the calling convention's stack capacity and caller buffer to the
shared word-level memory model. The last two words hold the saved frame pointer and link register. -/

set_option autoImplicit false

namespace LeanGen.AArch64.Preservation

export LeanGen.Native (patch patch_same patch_here patch_outside Outside Outside.packet_eq
  localBytes_length packet packet_length packet_append packet_local)

variable {off n : Nat} {w : Words}

private theorem stack_bound {c : Activation} (within : off / 8 < c.capacity) :
    off / 8 < c.frame.count := by
  exact Nat.lt_trans within (Nat.lt_add_of_pos_right (by decide))

theorem stack_cell {c : Activation} (within : off / 8 < c.capacity) (fit : off%8+n ≤ 8) :
    ∃ tail, cells c.frame.start w c.frame.count =
      Eq ((localBytes w off n).At (c.sp + off.toUInt64).toBitVec) ⋆ tail ∧
    ∀ x : Int, cells c.frame.start (patch w off n x) c.frame.count =
      Eq ((Int.toBytes n x).At (c.sp + off.toUInt64).toBitVec) ⋆ tail := by
  exact Native.Storage.stack_cell (f := c.frame) (stack_bound within) fit

theorem range_access {c : Activation} {m : DataMem} (within : Fits c off n)
    (positive : 0 < n) (fit : off%8+n ≤ 8) (held : c.frame.holds w m) :
    Mem.loadInt m (c.address off).toBitVec n = some (Int.ofBytes (localBytes w off n)) ∧
    ∀ x : Int, c.frame.holds (patch w off n x) (Mem.storeInt m (c.address off).toBitVec n x) := by
  rcases within with stack | ⟨lo,hi⟩
  · rw [Activation.address, ite_eq_left (by have := c.space; unfold bufferStart; omega)]
    exact Native.Storage.slice_access (f := c.frame) (stack_bound (c := c) (by omega)) fit held
  · rw [Activation.address, ite_eq_right (by omega)]
    exact Native.Storage.borrow_access (f := c.frame) lo hi fit held

end LeanGen.AArch64.Preservation
