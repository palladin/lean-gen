import LeanGenX64.Preservation.Arguments

/-! General slot loads. Both the return register and the registers used by
arithmetic and control flow are covered by this single instruction lemma. -/

set_option autoImplicit false
namespace LeanGen.X64
namespace Preservation

open Kraken (WellFormedLayout)

variable {s t : BuildState} {m : Image} {o : Origin}

/-- Every loadable value is either a literal, a previously initialized
word in the frame, or the address of local storage. -/
inductive Holds (c : Activation) (w : Words) : Slot → UInt64 → Prop
  | lit {n} : n < 2 ^ 64 → Holds c w (.literal n) n.toUInt64
  | slot {i} : i < c.capacity → Holds c w (.stack (i*8)) (w i)
  | addr {off} : Holds c w (.address off) (c.sp + off.toUInt64)

variable {post : MachineState → Prop} {r : Reg64s} {flags : StatusFlags} {w : Words}

theorem load_exec {c : Activation} {a : Slot} {v : UInt64} {x : Word}
    (built : (Build.load x a).run s = .ok ((), t)) (placed : Loaded m o t)
    (sp : r.rsp = c.sp) (value : Holds c w a v)
    (next : Reaches m.program c.frame post (pos o t) (r.set64 x.reg v.toBitVec) flags w) :
    Reaches m.program c.frame post (pos o s) r flags w := by
  intro z data hm
  cases value with
  | @lit n fits =>
    have eq : push s (.literal x n) = t := (Prod.mk.inj (Except.ok.inj built)).2
    subst t
    obtain ⟨tail,hd⟩ := placed.last
    change m.program.drop _ = Frame.op (.mov (.reg (.low x.reg .W64)) (.imm (.int64 (.ofNat n)))) :: tail at hd
    apply step_at (Frame.head hd)
    simp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, ConstExpr.interp!,
      Kraken.Effects.All]
    rw [pos_push] at next
    exact next z data hm
  | @slot i hi =>
    have eq : push s (.load .double x .stack (i*8)) = t :=
      (Prod.mk.inj (Except.ok.inj built)).2
    subst t
    obtain ⟨tail,hd⟩ := placed.last
    change m.program.drop _ = Frame.load x.reg .rsp (.ofNat (i*8)) :: tail at hd
    have read := (cells_load_store hi hm).1
    have addr : r.get64 .rsp + (Int64.ofNat (i*8)).toBitVec = wordAddr c.frame.start i := by
      change r.rsp.toBitVec + _ = _
      rw [sp]
      rfl
    apply step_at (Frame.head hd)
    simp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
      AddrExpr.interp, ConstExpr.interp!, BitVec.signed, BitVec.toAddressSize, Width.bits,
      Kraken.Effects.All]
    have take (v : BitVec 64) : v.take 64 = v := by simp [BitVec.take, BitVec.extractLsb']
    change Mem.loadInt _ _ Width.W64.bytes = _ at read
    simp only [BitVec.ofInt_add, BitVec.ofInt_toInt, take, Int.add_zero, addr, BitVec.setWidth_eq,
      show BitVec.ofInt 64 (Int64.ofNat (i*8)).toInt = (Int64.ofNat (i*8)).toBitVec from BitVec.ofInt_toInt,
      MachineData.load,read,Kraken.Effects.All_require_read_access,Width.bits]
    rw [pos_push] at next
    simp only [UInt64.toBytes,BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
    exact next z data hm
  | @addr off =>
    have eq : push s (.offset x .stack off) = t := (Prod.mk.inj (Except.ok.inj built)).2
    subst t
    obtain ⟨tail,hd⟩ := placed.last
    change m.program.drop _ = Frame.op (.lea (.low x.reg .W64)
      ⟨some (.reg .rsp), none, .int64 (.ofInt off)⟩) :: tail at hd
    apply step_at (Frame.head hd)
    simp only [Directive.interp, Instr.interp, Operation.interp, MachineData.setReg, Reg64s.set,
      Reg64s.get64, AddrExpr.interp, ConstExpr.interp!, BitVec.signed,
      BitVec.toAddressSize, Width.bits, Kraken.Effects.All]
    have take (v : BitVec 64) : v.take 64 = v := by simp [BitVec.take, BitVec.extractLsb']
    simp only [BitVec.ofInt_add, BitVec.ofInt_toInt, take, Int.add_zero, sp, BitVec.setWidth_eq]
    rw [show BitVec.ofInt 64 (Int64.ofInt off).toInt = BitVec.ofNat 64 off from BitVec.ofInt_toInt]
    rw [pos_push] at next
    exact next z data hm

end Preservation
end LeanGen.X64
