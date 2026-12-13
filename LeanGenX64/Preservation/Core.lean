import LeanGenX64.Preservation.Division
/-! Wrapping arithmetic, including division and remainder. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace LeanGen.X64.Preservation

def arithmeticStep : Build.Binary → Step
  | .add => .index .lhs .lhs .rhs .byte
  | .sub => .sub .lhs .rhs
  | .mul => .mul .lhs .rhs
  | .udiv => .udiv
  | .sdiv => .sdiv
  | .urem => .urem
  | .and => .bitAnd
  | .or => .bitOr
  | .xor => .bitXor

theorem arithmetic_exec (r : Reg64s) (op : Build.Binary) :
    ∃ c, ExecutesStep (arithmeticStep op) r
      (workRegs r (binary 64 op r.rax.toBitVec r.r12.toBitVec) r.r12.toBitVec c) := by
  cases op with
  | udiv => exact ⟨_, @Division.udiv r⟩
  | urem => exact ⟨_, @Division.urem r⟩
  | sdiv =>
    simp only [binary,extend,BitVec.setWidth_eq,BitVec.signExtend_eq]
    exact ⟨_, @Division.sdiv r⟩
  | add =>
    refine ⟨r.r13.toBitVec, ?_⟩
    intro m k i tail post z a data placed cont
    simp only [arithmeticStep,lowerStep,Word.reg,Size.width,reg,List.cons_append,List.nil_append] at placed
    apply step_at (Frame.head placed)
    simp only [op,Directive.interp, Instr.interp, Operation.interp, MachineData.setReg,
      Reg64s.set, Reg64s.set64, Reg64s.get64, AddrExpr.interp, ConstExpr.interp!, BitVec.signed,
      BitVec.toAddressSize, Width.bits, Kraken.Effects.All]
    simp [BitVec.ofInt_add, BitVec.ofInt_toInt, BitVec.take, BitVec.extractLsb']
    exact cont a
  | sub =>
    refine ⟨r.r13.toBitVec, ?_⟩
    intro m k i tail post z a data placed cont
    simp only [arithmeticStep,lowerStep,Word.reg,reg,List.cons_append,List.nil_append] at placed
    apply step_at (Frame.head placed)
    simp only [op,Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
      Reg64s.get, Reg.base, Reg.offset, Width.bits, BitVec.drop, BitVec.take,
      MachineData.set, MachineData.setReg, Reg64s.set, Reg64s.set64, Reg64s.get64, Kraken.Effects.All]
    have take (v : BitVec 64) : (v.extractLsb' 0 64).extractLsb' 0 64 = v := by simp [BitVec.extractLsb']
    simp only [take]
    apply cont
  | mul =>
    refine ⟨r.r13.toBitVec, ?_⟩
    intro m k i tail post z a data placed cont
    simp only [arithmeticStep,lowerStep,Word.reg,reg,List.cons_append,List.nil_append] at placed
    apply step_at (Frame.head placed)
    intro sf zf af pf
    simp only [Kraken.Effects.All, MachineData.setReg, Reg64s.set, Reg64s.set64, Reg64s.get,
      Reg64s.get64, Reg.base, Reg.offset, Width.bits, BitVec.drop, BitVec.take]
    simp [BitVec.extractLsb']
    apply cont


  | and | or | xor =>
    refine ⟨r.r13.toBitVec, ?_⟩
    intro m k i tail post z a data placed cont
    simp only [arithmeticStep,lowerStep,List.cons_append,List.nil_append] at placed
    apply step_at (Frame.head placed)
    simp only [op,Directive.interp,Instr.interp,Operation.interp,Operand.interp,RegOrMem.interp,
      Reg.rax,Reg.r12,get64_low,Reg64s.get64,MachineData.set,Kraken.Effects.All]
    intro af
    apply cont

theorem produces_wideBin {env : Cde.Dim.Env} {R : Relation env} {g : World} {s : BuildState} {w : Words}
    {left right : Slot} {x y : UInt64}
    (ty : NativeType) (op : Build.Binary)
    (ctx : Scope g R s) (l : Holds g.c w left x) (h : Holds g.c w right y) :
    Produces g s w (Build.wideBin ty op left right) (binResult ty op x y) := by
  intro v t built placed
  have fw : Forward (Build.binaryCore ty op) := by
    unfold Build.binaryCore Build.prepare
    apply Forward.bind
    · cases op <;> first | exact Forward.pure _ | exact (Forward.extend ..).bind fun _ => Forward.extend ..
    · intro; exact (Forward.emit _).bind fun _ => Forward.extend ..
  refine produces_two (out := (binResult ty op x y).toBitVec) ctx l h _ fw ?_ built placed
  intro r
  let signed := (op matches .sdiv)
  let a := prepared ty signed x.toBitVec
  let b := prepared ty signed y.toBitVec
  obtain ⟨c, core⟩ := arithmetic_exec {r with rax := .ofBitVec a, r12 := .ofBitVec b} op
  have eq : binary 64 op a b = binary (ty.bytes*8) op x.toBitVec y.toBitVec := by
    cases op <;> simp [a,b,prepared,signed,binary,extend]
  refine ⟨b,c,?_⟩
  rw [show (binResult ty op x y).toBitVec = narrow (ty.bytes*8) (binary 64 op a b) from
    congrArg (narrow (ty.bytes*8)) eq.symm]
  have code : Build.binaryCore ty op = (do
      Build.prepare ty signed
      Build.emit (arithmeticStep op)
      Build.extend .lhs ty.bytes) := by cases op <;> rfl
  rw [code]
  intro st u m o f ws post flags run p next
  exact Registers.bind (Registers.prepare {r with rax := x,r12 := y} ty signed)
    (Registers.bind (Registers.emit core) (Registers.width .lhs ty.bytes false (bytes_le ty))
      (Forward.extend ..)) ((Forward.emit _).bind fun _ => Forward.extend ..) run p next

end LeanGen.X64.Preservation
