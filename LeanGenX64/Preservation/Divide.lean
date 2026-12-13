import LeanGenX64.Preservation.Quotient
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
namespace LeanGen.X64.Preservation.Division
open Frame (Runs head next)
variable {m : Image} {k j : Nat} {tail : Program} {t : MachineData} {post : MachineState → Prop}

def unsignedCode (rem : Bool) : Program :=
  [op (.mov (.reg .r13) (.reg .rdx)), op (.xor (.reg .rdx) (.reg .rdx)), op (.div (.reg .r12))] ++
    (if rem then [op (.mov (.reg .rax) (.reg .rdx))] else []) ++ [op (.mov (.reg .rdx) (.reg .r13))]

def signedCode (rem : Bool) : Program :=
  [op (.mov (.reg .r13) (.reg .rdx)), op (.mov (.reg .rdx) (.reg .rax)),
   op (.sar (.reg .rdx) (.imm8 (.int64 63))), op (.idiv (.reg .r12))] ++
    (if rem then [op (.mov (.reg .rax) (.reg .rdx))] else []) ++ [op (.mov (.reg .rdx) (.reg .r13))]

def signedResult (rem : Bool) (x y : BitVec 64) :=
  if rem then x.srem y else divS x y

def unsignedResult (rem : Bool) (x y : BitVec 64) :=
  if rem then x - divU x y * y else divU x y

theorem unsigned (rem : Bool) (r : Reg64s) (nz : r.r12.toBitVec ≠ 0) :
    Block (unsignedCode rem) r
      {r with rax := .ofBitVec (unsignedResult rem r.rax.toBitVec r.r12.toBitVec), r13 := r.rdx} := by
  intro m k tail post z a data h cont
  have fit : (BitVec.ofNat 64 (r.rax.toBitVec.toNat / r.r12.toBitVec.toNat)).toNat =
      r.rax.toBitVec.toNat / r.r12.toBitVec.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) r.rax.toBitVec.isLt)]
  unfold unsignedCode at h
  simp only [List.append_assoc,List.cons_append,List.nil_append] at h
  apply step_at (head h)
  apply step_at (head (next h))
  simp only [op,Directive.interp,Instr.interp,Operation.interp,Operand.interp,RegOrMem.interp,
    Reg.rdx,get64_low,Reg64s.get64,MachineData.set,MachineData.setReg,
    Reg64s.set, Reg64s.set64,BitVec.xor_self,Width.bits,Kraken.Effects.All]
  intro af
  apply step_at (head (next (next h)))
  simp only [op,Directive.interp,Instr.interp,Operation.interp,RegOrMem.interp,
    Reg.r12,get64_low,Reg64s.get64,MachineData.setReg,
    Reg64s.set, Reg64s.set64,Width.bits,Kraken.Effects.All]
  simp only [Nat.zero_mul, Nat.zero_add,BitVec.toNat_zero,beq_eq_false_iff_ne.mpr nz,
    fit,
    bne_self_eq_false,Bool.or_self,Bool.false_eq_true,↓reduceIte,Kraken.Effects.All]
  intro status
  have last := next (next (next h))
  cases rem
  · apply step_at (head last)
    simp only [unsignedResult,Bool.false_eq_true,↓reduceIte,divU_eq,BitVec.udiv_def] at cont
    simp only [op,Directive.interp,Instr.interp,Operation.interp,Operand.interp,RegOrMem.interp,
      Reg.rdx,Reg.r13,get64_low,Reg64s.get64,MachineData.set,MachineData.setReg,
      Reg64s.set, Reg64s.set64,Kraken.Effects.All]
    exact cont status
  · apply step_at (head last)
    apply step_at (head (next last))
    simp only [unsignedResult,↓reduceIte,urem_eq,BitVec.umod_def] at cont
    simp only [op,Directive.interp,Instr.interp,Operation.interp,Operand.interp,RegOrMem.interp,
      Reg.rdx,Reg.r13,get64_low,Reg64s.get64,MachineData.set,MachineData.setReg,
      Reg64s.set, Reg64s.set64,Kraken.Effects.All]
    exact cont status

theorem signed (rem : Bool) (r : Reg64s) (nz : r.r12.toBitVec ≠ 0) (ne : r.r12.toBitVec ≠ -1) :
    Block (signedCode rem) r {r with
      rax := .ofBitVec (signedResult rem r.rax.toBitVec r.r12.toBitVec), r13 := r.rdx} := by
  intro m k tail post z a data h cont
  simp only [signedCode, List.append_assoc, List.cons_append, List.nil_append] at h
  apply step_at (head h)
  apply step_at (head (next h))
  apply step_at (head (next (next h)))
  simp only [op,Directive.interp,Instr.interp,Operation.interp,RegOrMem.interp,
    Reg.rax,Reg.rdx,get64_low,Reg64s.get64,MachineData.set,MachineData.setReg,
    Reg64s.set, Reg64s.set64,ShiftCountExpr.interpMasked, ShiftCountExpr.interp,ConstExpr.interp!,
    Width.bits,Kraken.Effects.All]
  intro af ov
  apply step_at (head (next (next (next h))))
  simp only [op,Directive.interp,Instr.interp,Operation.interp,RegOrMem.interp,
    Reg.r12,get64_low,Reg64s.get64,MachineData.setReg,
    Reg64s.set, Reg64s.set64,Width.bits,Kraken.Effects.All]
  simp only [show (((Int64.toBitVec 63).take 8).toNat &&& 63) = 63 from rfl,high,beq_eq_false_iff_ne.mpr nz,fits _ _ ne,bne_self_eq_false,Bool.or_self,
    Bool.false_eq_true,↓reduceIte,Kraken.Effects.All]
  intro status
  have last := next (next (next (next h)))
  cases rem
  · apply step_at (head last)
    simp only [signedResult, Bool.false_eq_true, ↓reduceIte, ← quotient] at cont
    simp only [op,Directive.interp,Instr.interp,Operation.interp,Operand.interp,RegOrMem.interp,
      Reg.rdx,Reg.r13,get64_low,Reg64s.get64,MachineData.set,MachineData.setReg,
      Reg64s.set, Reg64s.set64,Kraken.Effects.All]
    exact cont status
  · apply step_at (head last)
    apply step_at (head (next last))
    have rem_eq (x y : BitVec 64) : BitVec.ofInt 64 (x.toInt.tmod y.toInt) = x.srem y := by
      rw [← BitVec.toInt_srem, BitVec.ofInt_toInt]
    simp only [op,Directive.interp,Instr.interp,Operation.interp,Operand.interp,RegOrMem.interp,
      Reg.rdx,Reg.r13,get64_low,Reg64s.get64,MachineData.set,MachineData.setReg,
      Reg64s.set,Reg64s.set64,Kraken.Effects.All,rem_eq]
    exact cont status

end LeanGen.X64.Preservation.Division
