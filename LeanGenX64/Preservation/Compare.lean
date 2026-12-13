import LeanGenX64.Preservation.Integer
import LeanGenX64.Preservation.Registers

/-! Comparison instructions and the carry, zero, sign and overflow flags. -/

set_option autoImplicit false
namespace LeanGen.X64
namespace Preservation

open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)
open X64Cde (kernelOperations operand expressionAction statementAction resultAction)

variable {env : Dim.Env} {R S : Relation env} {g : World} {s u z : BuildState} {w : Words}
    {σ : Region} {t : Ty} {d : MachineData}

def flags (x y : BitVec 64) : StatusFlags :=
  let v := x - y
  .from_result v {
    cf := v.unsigned != x.unsigned - y.unsigned,
    af := (v.take 4).unsigned != (x.take 4).unsigned - (y.take 4).unsigned,
    of := v.signed != x.signed - y.signed}

theorem flag_carry (x y : BitVec 64) :
    (flags x y).cf = decide (x.toNat < y.toNat) := by
  simp only [flags, StatusFlags.from_result, BitVec.unsigned, BitVec.toNat_sub]
  have := x.isLt
  have := y.isLt
  rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq]
  omega

theorem flag_zero (x y : BitVec 64) : (flags x y).zf = decide (x = y) := by
  rw [flags, StatusFlags.from_result]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro eq
    have := congrArg (fun z => z + y) eq
    rw [BitVec.sub_add_cancel] at this
    exact this.trans (BitVec.zero_add y)
  · rintro rfl
    exact BitVec.sub_self _

theorem flag_signed (x y : BitVec 64) :
    ((flags x y).sf != (flags x y).of) = decide (x.toInt < y.toInt) := by
  simp only [flags, StatusFlags.from_result, BitVec.signed,
    BitVec.msb_eq_decide, BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub]
  have := x.isLt
  have := y.isLt
  rw [Bool.eq_iff_iff]
  rw [bne_iff_ne, ne_eq, Bool.eq_iff_iff, decide_eq_true_eq, bne_iff_ne, decide_eq_true_eq]
  omega


def bit (p : Bool) : UInt64 := if p then 1 else 0

def condition : Native.Comparison → X64.Comparison
  | .eq => .eq | .below => .below | .above => .above
  | .atMost => .atMost | .lt => .lt | .gt => .gt

def signedCC (cc : Native.Comparison) := cc matches .lt | .gt

def cmpArg (ty : NativeType) (cc : Native.Comparison) (x : BitVec 64) :=
  prepared ty (signedCC cc) x

def cmpResult (ty : NativeType) (cc : Native.Comparison) (x y : UInt64) : UInt64 :=
  bit ((condition cc).code.interp (flags (cmpArg ty cc x.toBitVec) (cmpArg ty cc y.toBitVec)))

theorem Registers.compare (r : Reg64s) (cc : X64.Comparison) :
    Registers (Build.emit (.compare cc)) r
      {r with rax := bit (cc.code.interp (flags r.rax.toBitVec r.r12.toBitVec))} := by
  apply Registers.emit
  intro m k i tail post z a data h next
  change m.program.drop k = Frame.op (.cmp (.reg .rax) (.reg .r12)) ::
    .instr (.regular .W64 .W8 (.setcc cc.code (.reg .al))) ::
    Frame.op (.movzx (.reg .rax) (.reg .al)) :: tail at h
  apply step_at (Frame.head h)
  apply step_at (Frame.head (Frame.next h))
  apply step_at (Frame.head (Frame.next (Frame.next h)))
  let f := flags r.rax.toBitVec r.r12.toBitVec
  have eq (b : Bool) :
      ((r.set .al (BitVec.ofNat 8 b.toNat)).get .al).zeroExtend 64 = (bit b).toBitVec := by
    change ((((r.rax.toBitVec.replaceLow (BitVec.ofNat 8 b.toNat)).drop 0).take 8).zeroExtend 64) = _
    generalize r.rax.toBitVec = x
    cases b <;> simp only [BitVec.replaceLow,BitVec.take,BitVec.drop,bit] <;> bv_decide
  simp only [Directive.interp,Instr.interp,Operation.interp, Reg.rax,Reg.r12,
    RegOrMem.interp, get64_low,Reg64s.get64,MachineData.set,MachineData.setReg,Kraken.Effects.All]
  rw [eq]
  exact next f

theorem produces_cmp {left right : Slot} {x y : UInt64}
    (ty : NativeType) (cc : Native.Comparison)
    (ctx : Scope g R s) (l : Holds g.c w left x) (h : Holds g.c w right y) :
    Produces g s w (Build.cmp ty cc left right) (cmpResult ty cc x y) := by
  intro v t built placed
  have fw : Forward (Build.compareCore ty cc) := by
    unfold Build.compareCore Build.prepare
    apply Forward.bind
    case g => intro; apply Forward.emit
    cases cc <;> first | exact Forward.pure _ | exact (Forward.extend ..).bind fun _ => Forward.extend ..
  refine produces_two (out := (cmpResult ty cc x y).toBitVec) ctx l h _ fw ?_ built placed
  intro r
  refine ⟨cmpArg ty cc y.toBitVec, r.r13.toBitVec, ?_⟩
  have proof : Registers (Build.prepare ty (signedCC cc) >>= fun _ => Build.emit (.compare (condition cc)))
      {r with rax := x, r12 := y}
      (workRegs r (cmpResult ty cc x y).toBitVec (cmpArg ty cc y.toBitVec) r.r13.toBitVec) :=
    Registers.bind (Registers.prepare {r with rax := x, r12 := y} ty (signedCC cc))
    (Registers.compare _ (condition cc)) (Forward.emit _)
  cases cc <;> exact @proof

theorem cmp_eq (ty : NativeType) (x y : UInt64) :
    cmpResult ty .eq x y = bit (decide (x = y)) := by
  change bit (flags x.toBitVec y.toBitVec).zf = _
  rw [flag_zero, decide_eq_decide.mpr UInt64.toBitVec_inj]

theorem cmp_cc (ty : NativeType) (x y : UInt64) :
    cmpResult ty .below x y = bit (decide (x.toNat < y.toNat)) := by
  change bit (flags x.toBitVec y.toBitVec).cf = _
  rw [flag_carry]
  rfl

theorem cmp_hi (ty : NativeType) (x y : UInt64) :
    cmpResult ty .above x y = bit (decide (y.toNat < x.toNat)) := by
  let s := flags x.toBitVec y.toBitVec
  change bit (!s.cf && !s.zf) = _
  apply congrArg bit
  unfold s
  rw [flag_carry,flag_zero,Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, ← BitVec.toNat_inj]
  change (¬x.toNat < y.toNat ∧ ¬x.toNat = y.toNat) ↔ _
  omega

theorem cmp_ls (ty : NativeType) (x y : UInt64) :
    cmpResult ty .atMost x y = bit (decide (x.toNat ≤ y.toNat)) := by
  let s := flags x.toBitVec y.toBitVec
  change bit (s.cf || s.zf) = _
  apply congrArg bit
  unfold s
  rw [flag_carry,flag_zero,Bool.eq_iff_iff]
  simp only [Bool.or_eq_true,decide_eq_true_eq, ← BitVec.toNat_inj]
  change (x.toNat < y.toNat ∨ x.toNat = y.toNat) ↔ _
  omega

theorem cmp_lt (ty : NativeType) (x y : UInt64) :
    cmpResult ty .lt x y = bit (decide
      ((extend (ty.bytes*8) x.toBitVec).toInt < (extend (ty.bytes*8) y.toBitVec).toInt)) := by
  let a := extend (ty.bytes*8) x.toBitVec
  let b := extend (ty.bytes*8) y.toBitVec
  let s := flags a b
  change bit (s.sf != s.of) = bit (decide (a.toInt < b.toInt))
  rw [flag_signed]

theorem cmp_gt (ty : NativeType) (x y : UInt64) :
    cmpResult ty .gt x y = bit (decide
      ((extend (ty.bytes*8) y.toBitVec).toInt < (extend (ty.bytes*8) x.toBitVec).toInt)) := by
  let a := extend (ty.bytes*8) x.toBitVec
  let b := extend (ty.bytes*8) y.toBitVec
  let s := flags a b
  change bit (!s.zf && (s.sf == s.of)) = bit (decide (b.toInt < a.toInt))
  apply congrArg bit
  have h : (s.sf == s.of) = !(s.sf != s.of) := by cases s.sf <;> cases s.of <;> rfl
  rw [h]
  unfold s
  rw [flag_signed, flag_zero, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, ← BitVec.toInt_inj]
  omega

def Comparison (k : Cde.IntType) (cc : Native.Comparison) (fn : k.denote → k.denote → Bool) : Prop :=
  ∀ {env : Dim.Env} {g : World} {x y : k.denote} {a b : UInt64},
    Raw env g (.scalar (.int k)) x a → Raw env g (.scalar (.int k)) y b →
      cmpResult (.scalar (.int k)) cc a b = bit (fn x y)

theorem int_equal (k : Cde.IntType) : Comparison k .eq (Semantics.scalarNum (.int k)).equal := by
  intro env g x y a b hx hy
  rw [cmp_eq]
  apply congrArg bit
  rw [Bool.eq_iff_iff, decide_eq_true_eq, ← UInt64.toBitVec_inj, int_iff.mp hx, int_iff.mp hy]
  have equal : (Semantics.scalarNum (.int k)).equal x y = true ↔ x = y := by
    cases k <;> exact beq_iff_eq
  have le : k.width ≤ 64 := (Cde.Scalar.int k).width_bounds.2
  rw [equal, ← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (BitVec.toNat_lt_twoPow_of_le le), Nat.mod_eq_of_lt (BitVec.toNat_lt_twoPow_of_le le),
    BitVec.toNat_inj, Cde.IntType.toBitVec_inj]

theorem int_order (k : Cde.IntType) (flip : Bool) :
    Comparison k (if k.isSigned then (if flip then .gt else .lt) else (if flip then .above else .below))
      (fun x y => if flip then (Semantics.scalarNum (.int k)).lt y x
        else (Semantics.scalarNum (.int k)).lt x y) := by
  have lt (x y : k.denote) :
      (Semantics.scalarNum (.int k)).lt x y = (if k.isSigned then
        decide ((k.toBitVec x).toInt < (k.toBitVec y).toInt)
        else decide ((k.toBitVec x).toNat < (k.toBitVec y).toNat)) := by
    cases k <;> first | rfl | (apply Bool.eq_iff_iff.mpr; simp [Cde.IntType.isSigned, Cde.IntType.toBitVec,
      Int8.lt_iff_toBitVec_slt, Int16.lt_iff_toBitVec_slt, Int32.lt_iff_toBitVec_slt,
      Int64.lt_iff_toBitVec_slt, BitVec.slt_iff_toInt_lt])
  intro env g x y a b hx hy
  have pos : 0 < k.width := (Cde.Scalar.int k).width_bounds.1
  have le : k.width ≤ 64 := (Cde.Scalar.int k).width_bounds.2
  have nat {x : k.denote} {a : UInt64} (h : Raw env g (.scalar (.int k)) x a) :
      a.toNat = (k.toBitVec x).toNat := by
    change a.toBitVec.toNat = _
    rw [int_iff.mp h, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (BitVec.toNat_lt_twoPow_of_le le)]
  have signed {x : k.denote} {a : UInt64} (h : Raw env g (.scalar (.int k)) x a) :
      (extend ((LeanGen.Native.NativeType.scalar (.int k)).bytes * 8) a.toBitVec).toInt = (k.toBitVec x).toInt := by
    rw [nativeWidth, Cde.Scalar.width, extend_eq pos le, int_iff.mp h,
      BitVec.setWidth_setWidth_of_le _ le, BitVec.setWidth_eq, BitVec.toInt_signExtend_of_le le]
  cases eq : k.isSigned <;> cases flip <;>
    simp only [lt, eq, Bool.false_eq_true, ↓reduceIte, cmp_cc, cmp_hi, cmp_lt, cmp_gt,
      nat hx, nat hy, signed hx, signed hy]

end Preservation
end LeanGen.X64
