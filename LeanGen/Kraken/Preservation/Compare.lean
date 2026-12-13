import LeanGen.Kraken.Preservation.Integer

/-! Comparison instructions and the carry, zero, sign and overflow flags. -/

set_option autoImplicit false
namespace LeanGen.AArch64
namespace Preservation

open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)
open AArch64Cde (kernelOperations operand expressionAction statementAction resultAction)

variable {env : Dim.Env} {R S : Relation env} {g : World} {s u z : BuildState} {w : Words}
    {σ : Region} {t : Ty} {d : MachineData}

def flags (x y : BitVec 64) : StatusFlags := StatusFlags.subs (x-y) x y

theorem flag_carry (x y : BitVec 64) :
    (flags x y).c = decide (y.toNat ≤ x.toNat) := by
  simp only [flags, StatusFlags.subs, StatusFlags.from_result, BitVec.unsigned,
    BitVec.toNat_sub]
  have := x.isLt
  have := y.isLt
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  omega

theorem flag_zero (x y : BitVec 64) : (flags x y).z = decide (x = y) := by
  rw [flags, StatusFlags.subs, StatusFlags.from_result]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro eq
    have := congrArg (fun z => z + y) eq
    rw [BitVec.sub_add_cancel] at this
    exact this.trans (BitVec.zero_add y)
  · rintro rfl
    exact BitVec.sub_self _

theorem flag_signed (x y : BitVec 64) :
    ((flags x y).n != (flags x y).v) = decide (x.toInt < y.toInt) := by
  simp only [flags, StatusFlags.subs, StatusFlags.from_result, BitVec.signed,
    BitVec.msb_eq_decide, BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub]
  have := x.isLt
  have := y.isLt
  rw [Bool.eq_iff_iff]
  rw [bne_iff_ne, ne_eq, Bool.eq_iff_iff, decide_eq_true_eq, bne_iff_ne, decide_eq_true_eq]
  omega

def select (cc : CondCode) (s : StatusFlags) : BitVec 64 :=
  if cc.invert.interp s then 0 else 1

theorem Registers.compare (r : Reg64s) (a : StatusFlags) (cc : CondCode) :
    let f := flags r.X9.toBitVec r.X10.toBitVec
    Registers (do
      Build.emit (.SUBS_s .XZR .X9 (shift .X10))
      Build.emit (.CSINC .X9 .XZR .XZR cc.invert)) r
      {r with X9 := .ofBitVec (select cc f)} a f := by
  intro f
  refine Registers.bind (b := f) (r' := r) (Registers.emit ?_) (Registers.emit ?_) (Forward.emit _)
  · intro m k frame w post h next mem hm
    apply step_at h
    simp only [instr, Directive.interp, Instr.interp, Operation.interp, Reaches.regZr,
      shift, ShiftRegExpr.interp, show (Int64.toInt 0).toNat = 0 from rfl, BitVec.shiftLeft_zero,
      MachineData.setRegOrZr, Kraken.Effects.All]
    exact next mem hm
  · intro m k frame w post h next mem hm
    apply step_at h
    simp only [instr, Directive.interp, Instr.interp, Operation.interp, Reaches.regZr,
      MachineData.setRegOrZr, Kraken.Effects.All]
    exact next mem hm


def cmpArg (ty : NativeType) (cc : CondCode) (x : BitVec 64) :=
  if cc == .LT || cc == .GT then extend (ty.bytes*8) x else x

def cmpResult (ty : NativeType) (cc : CondCode) (x y : UInt64) : UInt64 :=
  .ofBitVec (select cc (flags (cmpArg ty cc x.toBitVec) (cmpArg ty cc y.toBitVec)))

theorem produces_cmp {left right : Slot} {x y : UInt64}
    (ty : NativeType) (cc : CondCode)
    (ctx : Scope g R s) (l : Holds g.c w left x) (h : Holds g.c w right y) :
    Produces g s w (Build.cmp ty cc left right) (cmpResult ty cc x y) := by
  intro v t built placed
  have fw : Forward (Build.compareCore ty cc) := by
    unfold Build.compareCore
    dsimp only
    split <;> repeat' first | with_reducible apply Forward.emit | with_reducible apply Forward.signExtend
                             | with_reducible apply Forward.bind | intro _
  refine produces_two (out := (cmpResult ty cc x y).toBitVec) ctx l h _ fw ?_ built placed
  intro r a
  let l := cmpArg ty cc x.toBitVec
  let h := cmpArg ty cc y.toBitVec
  refine ⟨h, r.X11.toBitVec, flags l h, ?_⟩
  unfold Build.compareCore
  dsimp only
  unfold l h cmpResult cmpArg
  split
  · intro s u m o f w post run pl next
    exact Registers.bind (Registers.extend .X9 (ty.bytes*8))
      (Registers.bind (Registers.extend .X10 (ty.bytes*8))
        (Registers.compare _ a cc) ((Forward.emit _).bind fun _ => Forward.emit _))
      ((Forward.signExtend ..).bind fun _ =>
        (Forward.emit _).bind fun _ => Forward.emit _) run pl next
  · intro s u m o f w post run pl next
    exact Registers.compare {r with X9 := x, X10 := y} a cc run pl next

def bit (p : Bool) : UInt64 := if p then 1 else 0

theorem cmp_eq (ty : NativeType) (x y : UInt64) :
    cmpResult ty .EQ x y = bit (decide (x = y)) := by
  change UInt64.ofBitVec (if !(flags x.toBitVec y.toBitVec).z then 0 else 1) = _
  rw [flag_zero, decide_eq_decide.mpr UInt64.toBitVec_inj]
  cases decide (x = y) <;> rfl

theorem cmp_cc (ty : NativeType) (x y : UInt64) :
    cmpResult ty .CC x y = bit (decide (x.toNat < y.toNat)) := by
  change UInt64.ofBitVec (if (flags x.toBitVec y.toBitVec).c then 0 else 1) = _
  rw [flag_carry]
  change UInt64.ofBitVec (if decide (y.toNat ≤ x.toNat) then 0 else 1) = _
  by_cases lt : x.toNat < y.toNat
  · simp [lt, Nat.not_le.mpr lt, bit]
  · simp [lt, Nat.le_of_not_lt lt, bit]

theorem cmp_hi (ty : NativeType) (x y : UInt64) :
    cmpResult ty .HI x y = bit (decide (y.toNat < x.toNat)) := by
  let s := flags x.toBitVec y.toBitVec
  change UInt64.ofBitVec (if (!s.c || s.z) then 0 else 1) = _
  have cond : (!s.c || s.z) = !decide (y.toNat < x.toNat) := by
    unfold s
    rw [flag_carry, flag_zero, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, ← BitVec.toNat_inj]
    change (¬y.toNat ≤ x.toNat ∨ x.toNat = y.toNat) ↔ ¬y.toNat < x.toNat
    omega
  rw [cond]
  cases decide (y.toNat < x.toNat) <;> rfl

theorem cmp_ls (ty : NativeType) (x y : UInt64) :
    cmpResult ty .LS x y = bit (decide (x.toNat ≤ y.toNat)) := by
  let s := flags x.toBitVec y.toBitVec
  change UInt64.ofBitVec (if (s.c && !s.z) then 0 else 1) = _
  have cond : (s.c && !s.z) = !decide (x.toNat ≤ y.toNat) := by
    unfold s
    rw [flag_carry, flag_zero, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, ← BitVec.toNat_inj]
    change (y.toNat ≤ x.toNat ∧ ¬x.toNat = y.toNat) ↔ ¬x.toNat ≤ y.toNat
    omega
  rw [cond]
  cases decide (x.toNat ≤ y.toNat) <;> rfl


theorem cmp_lt (ty : NativeType) (x y : UInt64) :
    cmpResult ty .LT x y = bit (decide
      ((extend (ty.bytes*8) x.toBitVec).toInt < (extend (ty.bytes*8) y.toBitVec).toInt)) := by
  let a := extend (ty.bytes*8) x.toBitVec
  let b := extend (ty.bytes*8) y.toBitVec
  let s := flags a b
  change UInt64.ofBitVec (if s.n == s.v then 0 else 1) = bit (decide (a.toInt < b.toInt))
  rw [← flag_signed]
  change UInt64.ofBitVec (if s.n == s.v then 0 else 1) = bit (!(s.n == s.v))
  cases s.n == s.v <;> rfl

theorem cmp_gt (ty : NativeType) (x y : UInt64) :
    cmpResult ty .GT x y = bit (decide
      ((extend (ty.bytes*8) y.toBitVec).toInt < (extend (ty.bytes*8) x.toBitVec).toInt)) := by
  let a := extend (ty.bytes*8) x.toBitVec
  let b := extend (ty.bytes*8) y.toBitVec
  let s := flags a b
  change UInt64.ofBitVec (if s.z || (s.n != s.v) then 0 else 1) = bit (decide (b.toInt < a.toInt))
  have cond : (s.z || (s.n != s.v)) = !decide (b.toInt < a.toInt) := by
    unfold s
    rw [flag_signed, flag_zero, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, ← BitVec.toInt_inj]
    omega
  rw [cond]
  cases decide (b.toInt < a.toInt) <;> rfl

def Comparison (k : Cde.IntType) (cc : CondCode) (fn : k.denote → k.denote → Bool) : Prop :=
  ∀ {env : Dim.Env} {g : World} {x y : k.denote} {a b : UInt64},
    Raw env g (.scalar (.int k)) x a → Raw env g (.scalar (.int k)) y b →
      cmpResult (.scalar (.int k)) cc a b = bit (fn x y)

theorem int_equal (k : Cde.IntType) : Comparison k .EQ (Semantics.scalarNum (.int k)).equal := by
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
    Comparison k (if k.isSigned then (if flip then .GT else .LT) else (if flip then .HI else .CC))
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
end LeanGen.AArch64
