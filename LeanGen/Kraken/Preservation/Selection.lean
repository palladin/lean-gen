import LeanGen.Kraken.Preservation.Integer

/-! Instruction selection for immediate operands and 32-bit register arithmetic. -/

set_option autoImplicit false
namespace LeanGen.AArch64.Preservation

variable {env : Cde.Dim.Env} {R : Relation env} {g : World} {s : BuildState} {w : Words}

private theorem immediate32 (x : BitVec 64) :
    BitVec.ofInt 32 x.toInt = x.setWidth 32 := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt, BitVec.toInt_setWidth, BitVec.toInt_eq_toNat_bmod,
    Int.bmod_bmod_of_dvd (by decide : (2:Nat)^32 ∣ 2^64)]

theorem Registers.emit32 {op : Operation .W32} {r r' : Reg64s} {a : StatusFlags}
    (proof : ∀ {m : Image} {k : Nat} {f : Frame} {w : Words} {post : MachineState → Prop},
      m.program[k]? = some (.instr ⟨.W32, op⟩) →
      Reaches m.program f post (k+1) r' a w → Reaches m.program f post k r a w) :
    Registers (Build.emit32 op) r r' a a := by
  intro s u m o f w post run placed next
  obtain rfl : push s (.instr ⟨.W32, op⟩) = u := (Prod.mk.inj (Except.ok.inj run)).2
  rw [pos_push] at next
  exact proof placed.last next

theorem Registers.addImmediate (ty : NativeType) (sub : Bool) (n : Nat) (r : Reg64s) (a : StatusFlags) :
    Registers (Build.addImmediate ty sub n) r
      {r with X9 := binResult ty (if sub then .sub else .add) r.X9 n.toUInt64} a a := by
  unfold Build.addImmediate
  dsimp only [binResult]
  split
  · next width =>
    rw [width, narrow_eq (by decide : 0 < 4*8) (by decide)]
    cases sub <;> apply Registers.emit32 <;> intro m k f w post h next data hm <;>
      simp only [Bool.false_eq_true, ↓reduceIte] at h <;> apply step_at h
    all_goals
      simp only [Directive.interp, Instr.interp, Operation.interp, ExtOrImmReg.interp,
        ConstExpr.interp!, MachineData.setRegOrSp, Kraken.Effects.All]
      simp only [Bool.false_eq_true, ↓reduceIte, binary, BitVec.setWidth_add _ _ (by decide : 4*8 ≤ 64),
        setWidth_sub (by decide : 4*8 ≤ 64)] at next
      have imm := immediate32 (Int64.ofNat n).toBitVec
      have reg : r.getRegOrSp .W9 = r.X9.toBitVec.setWidth 32 := take_width _
      rw [reg, show BitVec.ofInt 32 (Int64.ofNat n).toInt =
        n.toUInt64.toBitVec.setWidth 32 from imm]
      exact next data hm
  · let val := binary (ty.bytes*8) (if sub then .sub else .add) r.X9.toBitVec n.toUInt64.toBitVec
    intro st u m o f w post run placed next
    refine Registers.bind (r' := {r with X9 := .ofBitVec val}) (b := a)
      (Registers.emit ?_) (Registers.narrow .X9 (ty.bytes*8)) (Forward.narrow ..) run placed next
    intro m k f w post h next data hm
    cases sub <;>
      simp only [Bool.false_eq_true, ↓reduceIte] at h <;> apply step_at h <;>
      simp only [instr,Directive.interp,Instr.interp,Operation.interp,Reaches.regSp,
        ExtOrImmReg.interp,ConstExpr.interp!,MachineData.setRegOrSp,Kraken.Effects.All]
    all_goals
      rw [show BitVec.ofInt 64 (Int64.ofNat n).toInt = n.toUInt64.toBitVec from BitVec.ofInt_toInt]
      exact next data hm

theorem produces_immediate {left : Slot} {x : UInt64} (ty : NativeType) (sub : Bool) (n : Nat)
    (ctx : Scope g R s) (l : Holds g.c w left x) :
    Produces g s w (Build.immediateBin ty sub left n)
      (binResult ty (if sub then .sub else .add) x n.toUInt64) := by
  refine produces_one (out := (binResult ty (if sub then .sub else .add) x n.toUInt64).toBitVec)
    ctx l _ (Forward.addImmediate ..) ?_
  intro r flags
  exact Registers.addImmediate ty sub n {r with X9 := x} flags

private theorem word_exec {ty : NativeType} (width : ty.bytes = 4)
    {op : Build.Binary} {inst : Operation .W32} (chosen : Build.wordOp? op = some inst)
    (r : Reg64s) (a : StatusFlags) :
    Registers (Build.emit32 inst) r
      {r with X9 := binResult ty op r.X9 r.X10} a a := by
  apply Registers.emit32
  intro m k f w post h next data hm
  have left : r.getRegOrZr .W9 = r.X9.toBitVec.setWidth 32 := take_width _
  have right : r.getRegOrZr .W10 = r.X10.toBitVec.setWidth 32 := take_width _
  cases op <;> simp [Build.wordOp?] at chosen <;> subst inst <;> apply step_at h
  all_goals
    simp only [Directive.interp, Instr.interp, Operation.interp, ShiftRegExpr.interp,
      show (Int64.toInt 0).toNat = 0 from rfl, BitVec.shiftLeft_zero, left, right,
      show r.getRegOrZr .WZR = 0#32 from rfl, BitVec.add_zero,
      MachineData.setRegOrZr, Kraken.Effects.All]
    simp only [binResult, width, narrow_eq (by decide : 0 < 4*8) (by decide), binary,
      BitVec.setWidth_add _ _ (by decide : 4*8 ≤ 64), setWidth_sub (by decide : 4*8 ≤ 64),
      BitVec.setWidth_mul _ _ (by decide : 4*8 ≤ 64),
      BitVec.setWidth_and, BitVec.setWidth_or, BitVec.setWidth_xor] at next
    exact next data hm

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
        (Build.emit32 inst) (Forward.emit32 _) ?_ built placed
      intro r flags
      exact ⟨y.toBitVec, r.X11.toBitVec, flags,
        word_exec width chosen {r with X9 := x, X10 := y} flags⟩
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

end LeanGen.AArch64.Preservation
