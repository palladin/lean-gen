import LeanGenX64.Preservation.Regular
/-! Place the single-register theorem under the same call contract as a
regular function. A leaf does not consume any of the caller's reservation. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
namespace LeanGen.X64.Preservation
open CdeTop (Param ProcArgs Kernel)
open X64Cde (kernelOperations)
open Kraken.X64.SysV Kraken.Stack Std.ExtHashMap

variable {ps : List Param} {r : Cde.Scalar} {name : String} {m : Image}
    {mid final : BuildState} {ret : Slot} {src : ProcArgs ps → Except Semantics.Fault r.denote}

theorem selected_callee {term : CdeTop.Link.Term} {f : Function}
    {fn : UInt64 → Except Semantics.Fault UInt64}
    (valid : ∀ {e x v}, term = Native.Leaf.argument e → Native.Leaf.Evaluates e x v → fn x = .ok v)
    (selected : leaf? ⟨name,[.base .u64],.u64,term⟩ = some f)
    {k i : Nat} {tail : Program} (placed : m.program.drop k = segment f.code i ++ tail)
    {bytes : Nat} (room : 8 ≤ bytes) :
    Callee m bytes name [.base .u64] .u64 fn := by
  obtain ⟨label,_,run⟩ := Leaf.placed_correct valid selected placed
  refine ⟨k,label,room,?_⟩
  intro xs d x y ra P
  dsimp only
  intro inputs call
  have input : Runtime.decode .u64 d.regs.rdi = xs := inputs.1.2
  have decode (v : UInt64) : Runtime.decode .u64 v = v := by
    rw [Runtime.decode,← Cde.Scalar.toBits_u64,Cde.Scalar.ofBits_toBits]
  rw [decode] at input
  let Q := Reserve (bytes-8) d.regs.rsp.toBitVec ⋆ P
  have proof := run d.regs.rdi Q ra
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? (Image.find_label label)] at proof
  have entry : Kraken.X64.SysV.Call 0 Q ra d := by
    refine ⟨call.1, call.2.1,?_⟩
    simp only [Reserve,Owned.zero,emp_sep]
    exact call.2.2
  have exec := m.lift (proof d ⟨entry,rfl⟩)
  obtain ⟨q,_,_,val⟩ := reached (m := m) exec
  change Observes m (fn xs) _ _
  rw [← input,val]
  refine eventually_weaken _ _ _ _ ?_ exec
  rintro z ⟨pc,⟨sp,df,saved,mem⟩,value⟩
  have same := Except.ok.inj (value.symm.trans val)
  simp only [Reserve,Owned.zero,emp_sep] at mem
  exact ⟨pc,⟨sp,df,saved,mem⟩,⟨by decide,z.data.regs.rax.toNat_lt_size⟩,(decode _).trans same⟩

end LeanGen.X64.Preservation
