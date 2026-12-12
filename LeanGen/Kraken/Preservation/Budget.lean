import LeanGen.Kraken.Preservation.Kernel

/-! Splitting the caller's reservation between a procedure and its callees.
The helper contracts can use any larger stack reservation. -/

set_option autoImplicit false
namespace LeanGen.AArch64.Preservation
open Kraken.AArch64.AAPCS64 Kraken.Stack Std.ExtHashMap

theorem reserve_split {total localSize : Nat} (le : localSize ≤ total) (fit : total ≤ 2^64)
    (sp : BitVec 64) (P : DataMem → Prop) :
    Reserve total sp ⋆ P = Reserve localSize sp ⋆
      (Reserve (total-localSize) (sp - BitVec.ofNat 64 localSize) ⋆ P) := by
  let more := total - localSize
  have eq : more + localSize = total := by unfold more; omega
  have split := Owned.split more localSize (sp - BitVec.ofNat 64 total) (by omega)
  rw [eq] at split
  have sub : sp - BitVec.ofNat 64 total = sp - BitVec.ofNat 64 localSize - BitVec.ofNat 64 more := by
    rw [BitVec.sub_sub, ← BitVec.ofNat_add, Nat.add_comm localSize, eq]
  have add : sp - BitVec.ofNat 64 total + BitVec.ofNat 64 more = sp - BitVec.ofNat 64 localSize := by
    rw [sub,BitVec.sub_add_cancel]
  rw [add,sub] at split
  unfold Reserve
  rw [sub,split,sep_assoc,sep_comm_l]

theorem helper.grow {m : Image} {bytes total : Nat} {name : String} {fn}
    (h : helper m bytes name fn) (le : bytes ≤ total) (fit : total ≤ 2^64) :
    helper m total name fn := by
  intro i op
  obtain ⟨entry,run⟩ := h i op
  refine ⟨entry,?_⟩
  intro P t initial
  let Q := Reserve (total-bytes) (t.regs.SP.toBitVec - BitVec.ofNat 64 bytes) ⋆ P
  have call : Call bytes Q (m.pc (i+1)) t :=
    ⟨initial.1,initial.2.1,by rw [← reserve_split le fit]; exact initial.2.2⟩
  refine eventually_weaken _ _ _ _ ?_ (run Q t call)
  rintro q ⟨pc,⟨sp,saved,mem⟩,value⟩
  exact ⟨pc,⟨sp,saved,by rw [reserve_split le fit]; exact mem⟩,value⟩

theorem RuntimeLinked.grow {m : Image} {bytes total : Nat}
    (h : RuntimeLinked m bytes) (le : bytes ≤ total) (fit : total ≤ 2^64) :
    RuntimeLinked m total :=
  ⟨h.abort,h.cast.grow le fit,h.f32.grow le fit,h.f64.grow le fit⟩

end LeanGen.AArch64.Preservation
