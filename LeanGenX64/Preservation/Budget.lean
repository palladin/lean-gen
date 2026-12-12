import LeanGenX64.Preservation.Expression

/-! Splitting the caller's reservation between a procedure and its callees.
The helper contracts can use any larger stack reservation. -/

set_option autoImplicit false
namespace LeanGen.X64.Preservation
open Kraken.X64.SysV Kraken.Stack Std.ExtHashMap

theorem helper.grow {m : Image} {bytes total : Nat} {name : String} {fn}
    (h : helper m bytes name fn) (le : bytes ≤ total) (fit : total ≤ 2^64) :
    helper m total name fn := by
  intro i op
  obtain ⟨entry,hd,run⟩ := h i op
  refine ⟨entry,hd,?_⟩
  intro P t initial
  let Q := Reserve ((total-8)-(bytes-8)) (t.regs.rsp.toBitVec - BitVec.ofNat 64 (bytes-8)) ⋆ P
  have split := reserve_split (total := total-8) (localSize := bytes-8) (by omega) (by omega)
    t.regs.rsp.toBitVec P
  have call : Kraken.X64.SysV.Call (bytes-8) Q (m.pc (i+1)) t :=
    ⟨initial.1,initial.2.1,by simpa only [split,Q] using initial.2.2⟩
  refine eventually_weaken _ _ _ _ ?_ (run Q t call)
  rintro q ⟨pc,⟨sp,df,saved,mem⟩,value⟩
  exact ⟨pc,⟨sp,df,saved,by rw [split]; exact mem⟩,value⟩

theorem RuntimeLinked.grow {m : Image} {bytes total : Nat}
    (h : RuntimeLinked m bytes) (le : bytes ≤ total) (fit : total ≤ 2^64) :
    RuntimeLinked m total :=
  ⟨Nat.le_trans h.room le, fit,h.abort,h.cast.grow le fit,h.f32.grow le fit,h.f64.grow le fit⟩

end LeanGen.X64.Preservation
