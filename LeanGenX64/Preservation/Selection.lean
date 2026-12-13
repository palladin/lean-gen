import LeanGenX64.Preservation.Integer
import LeanGenX64.Preservation.Core

/-! Instruction selection for immediate operands and 32-bit register arithmetic. -/

set_option autoImplicit false
namespace LeanGen.X64.Preservation

variable {env : Cde.Dim.Env} {R : Relation env} {g : World} {s : BuildState} {w : Words}

private theorem immediate_step (sub word32 : Bool) (n : Nat) (r : Reg64s) :
    ExecutesStep (.addImm sub word32 n) r
      {r with rax := .ofBitVec (narrow (if word32 then 32 else 64)
        (binary 64 (if sub then .sub else .add) r.rax.toBitVec n.toUInt64.toBitVec))} := by
  intro m k i tail post z a data placed cont
  have get (b : Width) : r.get (.low .rax b) = r.rax.toBitVec.setWidth b.bits := by
    apply BitVec.eq_of_toNat_eq
    simp [Reg64s.get, Reg.base, Reg.offset, BitVec.drop, BitVec.take, BitVec.extractLsb', Reg64s.get64]
  cases word32 <;> cases sub
  all_goals
    simp [lowerStep] at placed
    apply step_at (Frame.head placed)
    simp only [Directive.interp,Instr.interp,Operation.interp,Operand.interp,RegOrMem.interp,
      ConstExpr.interp!, get, MachineData.set, MachineData.setReg, Kraken.Effects.All]
    simp [narrow, binary,
      BitVec.setWidth_add _ _ (by decide : 32 ≤ 64), setWidth_sub (by decide : 32 ≤ 64),
      BitVec.setWidth_eq] at cont
    first | apply cont | (rw [BitVec.add_comm]; apply cont)

theorem Registers.addImmediate (ty : NativeType) (sub : Bool) (n : Nat) (r : Reg64s) :
    Registers (Build.addImmediate ty sub n) r
      {r with rax := binResult ty (if sub then .sub else .add) r.rax n.toUInt64} := by
  have eq : binary (ty.bytes*8) (if sub then .sub else .add) r.rax.toBitVec n.toUInt64.toBitVec =
      binary 64 (if sub then .sub else .add) r.rax.toBitVec n.toUInt64.toBitVec := by cases sub <;> rfl
  intro st u m o f w post flags run placed next
  unfold Build.addImmediate at run
  dsimp only [binResult] at next
  rw [eq] at next
  by_cases small : ty.bytes < 4
  · rw [ite_eq_left small, show (ty.bytes == 4) = false by simp; omega] at run
    have h : ExecutesStep (.addImm sub false n) r
        {r with rax := .ofBitVec (binary 64 (if sub then .sub else .add)
          r.rax.toBitVec n.toUInt64.toBitVec)} := by
      intro m k i tail post z a data placed cont
      apply immediate_step sub false n r placed
      simpa [narrow] using cont
    exact Registers.bind (Registers.emit h)
      (Registers.width .lhs ty.bytes false ty.bytes_le_word) (Forward.extend ..) run placed next
  · rw [ite_eq_right small] at run
    have width : ty.bytes = 4 ∨ ty.bytes = 8 := by
      have := ty.bytes_le_word
      by_cases lt : ty.bytes < 8
      · have := small_bytes lt (by omega); omega
      · omega
    rcases width with h | h <;> rw [h] at run next
    · exact Registers.bind (Registers.emit (immediate_step sub true n r))
        Registers.pure (Forward.pure _) run placed next
    · exact Registers.bind (Registers.emit (immediate_step sub false n r))
        Registers.pure (Forward.pure _) run placed next

theorem produces_immediate {left : Slot} {x : UInt64} (ty : NativeType) (sub : Bool) (n : Nat)
    (ctx : Scope g R s) (l : Holds g.c w left x) :
    Produces g s w (Build.immediateBin ty sub left n)
      (binResult ty (if sub then .sub else .add) x n.toUInt64) := by
  refine produces_one (out := (binResult ty (if sub then .sub else .add) x n.toUInt64).toBitVec)
    ctx l _ (Forward.addImmediate ..) ?_
  intro r
  exact Registers.addImmediate ty sub n {r with rax := x}

private theorem word_exec {ty : NativeType} (width : ty.bytes = 4)
    {op : Build.Binary} {inst : Step} (chosen : Build.wordOp? op = some inst)
    (r : Reg64s) :
    ExecutesStep inst r
      {r with rax := binResult ty op r.rax r.r12} := by
  intro m k i tail post z a data placed next
  have get (b : Reg64) : r.get (.low b .W32) = (r.get64 b).setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    simp [Reg64s.get, Reg.base, Reg.offset, BitVec.drop, BitVec.take, BitVec.extractLsb']
  cases op <;> simp [Build.wordOp?] at chosen <;> subst inst
  all_goals
    simp [lowerStep] at placed
    apply step_at (Frame.head placed)
    try intro sf zf af pf
    try intro af
    simp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp,
      RegOrMem.interp, Reg.eax, Reg.r12d, get, Reg64s.get64, MachineData.set,
      MachineData.setReg, Kraken.Effects.All]
    simp only [binResult, width, narrow_eq (by decide : 0 < 4*8) (by decide), binary,
      BitVec.setWidth_add _ _ (by decide : 4*8 ≤ 64), setWidth_sub (by decide : 4*8 ≤ 64),
      BitVec.setWidth_mul _ _ (by decide : 4*8 ≤ 64),
      BitVec.setWidth_and, BitVec.setWidth_or, BitVec.setWidth_xor] at next
    first | apply next | (rw [BitVec.add_comm]; apply next)

theorem produces_registerBin {left right : Slot} {x y : UInt64}
    (ty : NativeType) (op : Build.Binary)
    (ctx : Scope g R s) (l : Holds g.c w left x) (h : Holds g.c w right y) :
    Produces g s w (Build.registerBin ty op left right) (binResult ty op x y) := by
  unfold Build.registerBin
  split
  · next width =>
    split
    · next inst chosen =>
      intro v t built placed
      refine produces_two (out := (binResult ty op x y).toBitVec) ctx l h
        (Build.emit inst) (Forward.emit _) ?_ built placed
      intro r
      exact ⟨y.toBitVec, r.r13.toBitVec,
        Registers.emit (word_exec width chosen {r with rax := x, r12 := y})⟩
    · exact produces_wideBin _ _ ctx l h
  · exact produces_wideBin _ _ ctx l h

theorem produces_bin {left right : Slot} {x y : UInt64}
    (ty : NativeType) (op : Build.Binary)
    (ctx : Scope g R s) (l : Holds g.c w left x) (h : Holds g.c w right y) :
    Produces g s w (Build.bin ty op left right) (binResult ty op x y) := by
  unfold Build.bin
  split
  · split
    · cases h; exact produces_immediate ty false _ ctx l
    · exact produces_registerBin _ _ ctx l h
  · split
    · cases h; exact produces_immediate ty true _ ctx l
    · exact produces_registerBin _ _ ctx l h
  · exact produces_registerBin _ _ ctx l h

end LeanGen.X64.Preservation
