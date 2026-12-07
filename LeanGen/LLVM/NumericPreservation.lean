import LeanGen.LLVM.SizePreservation

set_option autoImplicit false
namespace LeanGen.LLVM.Preservation
open Lean.IR (VarId)
open Cde (Region Dim Ty Scalar IntType)
private abbrev Src := Semantics.kernelOperations
private abbrev Dst := LLVMCde.kernelOperations
variable {env : Dim.Env} {σ : Region} {R : BodyRelation env}

theorem Holds.int_word {n : Nat} {slots : Nat → Nat} {k : IntType} {x : k.denote} {v M s regs m}
    (h : Holds (env := env) n slots (.scalar (.int k)) x v M s regs m) : WordAt v (fun _ => (k.toBitVec x).toNat) M s regs m := by
  obtain ⟨lo,raw,read,valid⟩ := h
  obtain ⟨_,rfl,decoded⟩ := valid.word
  exact ⟨lo,_,read,congrArg Eval.Value.word ((Eval.Value.decode_int_iff ..).mp decoded)⟩

private abbrev CompareCorrect (k : Scalar) (op : Compare) (src : k.denote → k.denote → Bool) : Prop :=
  ∀ (w : SizeWidth) (m : Eval.Memory) (a b : Nat) (x y : k.denote),
    (Eval.Value.word a).decodeScalar k = some x → (Eval.Value.word b).decodeScalar k = some y →
    (Eval.primitive w (.cmp op (.scalar k)) [.word a,.word b]).run m = .ok (.word (if src x y then 1 else 0),m)

private theorem comparison {k : Scalar} {p x : (Src env).Exp σ (.scalar k)} {q y : Dst.Exp σ (.scalar k)}
    {src : (Src env).Exp σ .bool} {dst : Dst.Exp σ .bool} (l : Expression R p q) (r : Expression R x y)
    (op : Compare) (result : k.denote → k.denote → Bool)
    (eval : ∀ st, src st = (do return result (← p st) (← x st)))
    (emit : LLVMCde.expressionAction dst = (do Build.primitive (.cmp op (.scalar k)) #[←LLVMCde.expressionAction q,←LLVMCde.expressionAction y]))
    (correct : CompareCorrect k op result) : Expression R src dst := by
  apply l.binary (z := .bool) r _ (by intros _ _ h; cases h) result eval emit
  intro n slots x y M m a b ha hb
  obtain ⟨aa,rfl,hx⟩ := ha.word
  obtain ⟨bb,rfl,hy⟩ := hb.word
  exact ⟨_,correct M.width m aa bb x y hx hy,ValueRep.flag.mpr rfl⟩

local macro "floatCmp" : tactic => `(tactic| (
  intro w m a b x y hx hy
  have left := ((Eval.Value.decode_word_iff ..).mp hx).2
  have right := ((Eval.Value.decode_word_iff ..).mp hy).2
  subst x y
  rfl))

private theorem int_eq (k : IntType) : CompareCorrect (.int k) .eq (Semantics.scalarNum (.int k)).equal := by
  intro w m a b x y hx hy
  rw [Eval.Value.decode_int_iff] at hx hy; subst a b
  have eq_iff : (Semantics.scalarNum (.int k)).equal x y = true ↔ x = y := by cases k <;> exact beq_iff_eq
  have yes : ((k.toBitVec x).toNat == (k.toBitVec y).toNat) = (Semantics.scalarNum (.int k)).equal x y := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,BitVec.toNat_inj,IntType.toBitVec_inj,eq_iff]
  change Except.ok (Eval.Value.word (if (k.toBitVec x).toNat == (k.toBitVec y).toNat then 1 else 0),m) = _
  rw [yes]

private theorem int_lt_bool (k : IntType) (x y : k.denote) :
    (Semantics.scalarNum (.int k)).lt x y = (if k.isSigned then decide ((k.toBitVec x).toInt < (k.toBitVec y).toInt)
      else decide ((k.toBitVec x).toNat < (k.toBitVec y).toNat)) := by
  cases k <;> first | rfl | (apply Bool.eq_iff_iff.mpr; simp [IntType.isSigned,IntType.toBitVec,
    Int8.lt_iff_toBitVec_slt,Int16.lt_iff_toBitVec_slt,Int32.lt_iff_toBitVec_slt,Int64.lt_iff_toBitVec_slt,BitVec.slt_iff_toInt_lt])

private theorem int_lt (k : IntType) (flip : Bool) :
    CompareCorrect (.int k) (if k.isSigned then (if flip then .sgt else .slt) else (if flip then .ugt else .ult))
      (fun x y => if flip then (Semantics.scalarNum (.int k)).lt y x else (Semantics.scalarNum (.int k)).lt x y) := by
  intro w m a b x y hx hy
  rw [Eval.Value.decode_int_iff] at hx hy; subst a b
  cases signed : k.isSigned <;> cases flip
  all_goals simp only [int_lt_bool,signed,Bool.false_eq_true,↓reduceIte,decide_eq_true_eq]
  all_goals first | exact Eval.signed_lt .. | exact Eval.signed_gt .. | (change Except.ok (Eval.Value.word (if decide _ then 1 else 0),m) = _; simp)

section
variable {k : Scalar} {a c : (Src env).Exp σ (.scalar k)} {b d : Dst.Exp σ (.scalar k)}

theorem Expression.equal (l : Expression R a b) (r : Expression R c d) :
    Expression R ((Src env).equal a c) (Dst.equal b d) := by
  apply comparison l r _ (Semantics.scalarNum k).equal (fun _ => rfl) rfl
  cases k with
  | int k => cases k <;> apply int_eq
  | f32 | f64 => floatCmp

theorem Expression.lt (l : Expression R a b) (r : Expression R c d) :
    Expression R ((Src env).lt a c) (Dst.lt b d) := by
  apply comparison l r _ (Semantics.scalarNum k).lt (fun _ => rfl) rfl
  cases k with
  | int k => exact int_lt k false
  | f32 | f64 => floatCmp

theorem Expression.gt (l : Expression R a b) (r : Expression R c d) :
    Expression R ((Src env).gt a c) (Dst.gt b d) := by
  apply comparison l r _ (Semantics.scalarNum k).gt (fun _ => rfl) rfl
  cases k with
  | int k => cases k <;> exact int_lt _ true
  | f32 | f64 => floatCmp

theorem Expression.neg (h : Expression R a b) : Expression R ((Src env).neg a) (Dst.neg b) := by
  cases k with
  | int k =>
    have tail (v : VarId) := Build.BodyAction.bind (Build.BodyAction.literal (.scalar (.int k)) 0)
      (fun z => Build.BodyAction.primitive (.binary .sub (.scalar (.int k))) #[z,v])
    refine ⟨.bind h.state tail,fun n slots st => ?_⟩
    apply Reads.bind (Environment.stable R n slots st) (h.reads n slots st) tail
    intro x v
    let P : Assertion := fun M s r m => Environment R n slots st M s r m ∧ Holds n slots (.scalar (.int k)) x v M s r m
    have stable : Stable P := (Environment.stable R n slots st).and (Operand.stable _ _)
    let neg := (Semantics.scalarNum (.int k)).neg x
    have run : Computes (do Build.primitive (.binary .sub (.scalar (.int k))) #[←Build.literal (.scalar (.int k)) 0,v])
        P (fun _ => (k.toBitVec neg).toNat) := by
      apply Computes.bind stable (Computes.literal _ 0 P)
      intro z
      apply Computes.binary _ (by intros _ _ eq; cases eq) z v (fun _ => 0) (fun _ => (k.toBitVec x).toNat) _
        (fun _ _ _ _ h => h.2) (fun _ _ _ _ h => Holds.int_word h.1.2)
      intro M s regs m _
      have bits : k.toBitVec neg = -(k.toBitVec x) := by cases k <;> rfl
      rw [bits,BitVec.toNat_neg]
      change Except.ok (Eval.Value.word ((0+2^k.width-(k.toBitVec x).toNat)%2^k.width),m) = _
      rw [Nat.zero_add]
    exact Computes.value (env := env) (t := .scalar (.int k)) (n := n) (slots := slots) neg run
      (fun _ _ _ _ _ _ _ => ValueRep.scalar.mpr ((Eval.Value.decode_int_iff ..).mpr rfl)) stable
  | f32 | f64 =>
    apply h.unary (z := .scalar _) (.fneg _) (by intros _ _ eq; cases eq) _ (fun _ => rfl) rfl
    intro n slots x M m raw valid
    obtain ⟨bits,rfl,dec⟩ := valid.word
    obtain ⟨width,rfl⟩ := (Eval.Value.decode_word_iff ..).mp dec
    first | exact ⟨_,rfl,ValueRep.scalar.mpr (xor_decode32 bits width)⟩
          | exact ⟨_,rfl,ValueRep.scalar.mpr (xor_decode64 bits width)⟩
end

theorem Expression.logAnd {a c : (Src env).Exp σ .u32} {b d : Dst.Exp σ .u32}
    (l : Expression R a b) (r : Expression R c d) : Expression R ((Src env).logAnd a c) (Dst.logAnd b d) := by
  apply l.binary r (.binary .and (.scalar .u32)) (by intros _ _ eq; cases eq) (· &&& ·) (fun _ => rfl) rfl
  intro n slots x y M m av bv lhs rhs
  obtain ⟨aa,rfl,decA⟩ := lhs.word
  obtain ⟨bb,rfl,decB⟩ := rhs.word
  rw [Eval.Value.decode_int_iff] at decA decB; subst aa bb
  exact ⟨_,rfl,ValueRep.scalar.mpr ((Eval.Value.decode_int_iff ..).mpr (BitVec.toNat_and ..).symm)⟩

theorem Expression.modConst {a : (Src env).Exp σ .u32} {b : Dst.Exp σ .u32}
    (h : Expression R a b) (d : UInt32) (hd : d ≠ 0) : Expression R ((Src env).modConst a d hd) (Dst.modConst b d hd) := by
  have tail (v : VarId) := Build.BodyAction.bind (Build.BodyAction.literal (.scalar .u32) d.toNat)
    (fun z => Build.BodyAction.primitive (.binary .urem (.scalar .u32)) #[v,z])
  refine ⟨.bind h.state tail,fun n slots st => ?_⟩
  apply Reads.bind (Environment.stable R n slots st) (h.reads n slots st) tail
  intro x v
  let P : Assertion := fun M s r m => Environment R n slots st M s r m ∧ Holds n slots .u32 x v M s r m
  have stable : Stable P := (Environment.stable R n slots st).and (Operand.stable _ _)
  have run : Computes (do Build.primitive (.binary .urem (.scalar .u32)) #[v,← Build.literal (.scalar .u32) d.toNat]) P
      (fun _ => x.toNat % d.toNat) := by
    apply Computes.bind stable (Computes.literal _ _ P)
    intro z
    apply Computes.binary _ (by intros _ _ eq; cases eq) v z (fun _ => x.toNat) (fun _ => d.toNat) _
      (fun _ _ _ _ h => Holds.int_word h.1.2) (fun _ _ _ _ h => h.2)
    intro M s regs m _
    exact Eval.unsigned_rem (.inr ⟨_,rfl⟩) _ _ (fun eq => hd (UInt32.toNat_inj.mp eq)) m
  exact Computes.value (env := env) (t := .u32) (n := n) (slots := slots) (x%d) run
    (fun _ _ _ _ _ _ _ => ValueRep.scalar.mpr ((Eval.Value.decode_int_iff ..).mpr BitVec.toNat_umod.symm)) stable

private theorem intCompareZero (k : IntType) {P : Assertion} (a z : VarId) (x y : Nat)
    (lhs : ∀ M s r m, P M s r m → WordAt a (fun _ => x) M s r m)
    (rhs : ∀ M s r m, P M s r m → WordAt z (fun _ => y) M s r m) :
    Computes (Build.primitive (.cmp .eq (.scalar (.int k))) #[a,z]) P (fun _ => if x==y then 1 else 0) :=
  Computes.binary _ (by intros _ _ eq; cases eq) _ _ _ _ _ lhs rhs (fun _ _ _ _ _ => rfl)

private def signedArm (k : IntType) (a b : VarId) : Build VarId := do
  let ty := NativeType.scalar (.int k)
  let min ← Build.literal ty (2^(k.width-1))
  let negOne ← Build.literal ty (2^k.width-1)
  let atMin ← Build.primitive (.cmp .eq ty) #[a,min]
  let atNeg ← Build.primitive (.cmp .eq ty) #[b,negOne]
  let over ← Build.primitive (.binary .and .flag) #[atMin,atNeg]
  Build.choose ty over (pure min) (Build.primitive (.binary .sdiv ty) #[a,b])

private theorem signedArmShape (k : IntType) (a b : VarId) : Build.BodyAction (signedArm k a b) :=
  .bind (.literal _ _) fun _ => .bind (.literal _ _) fun _ => .bind (.primitive _ _) fun _ =>
    .bind (.primitive _ _) fun _ => .bind (.primitive _ _) fun flag => .choose _ flag (.pure _) (.primitive _ _)

private theorem signedArmWord {P : Assertion} (stable : Stable P) (k : IntType) (a b : VarId)
    (x y : BitVec k.width) (nz : y.toNat ≠ 0)
    (lhs : ∀ M s r m, P M s r m → WordAt a (fun _ => x.toNat) M s r m)
    (rhs : ∀ M s r m, P M s r m → WordAt b (fun _ => y.toNat) M s r m) :
    Computes (signedArm k a b) P (fun _ => (x.sdiv y).toNat) := by
  let min := 2^(k.width-1); let neg := 2^k.width-1
  let ty := NativeType.scalar (.int k)
  apply Computes.bind stable (Computes.literal ty min P)
  intro mv
  have sm := stable.and (WordAt.stable mv (fun _ => min))
  apply Computes.bind sm (Computes.literal ty neg _)
  intro nv
  have sn := sm.and (WordAt.stable nv (fun _ => neg))
  apply Computes.bind sn (intCompareZero k a mv x.toNat min (fun M s r m h => lhs M s r m h.1.1) (fun _ _ _ _ h => h.1.2))
  intro am
  have sa := sn.and (WordAt.stable am (fun _ => if x.toNat==min then 1 else 0))
  apply Computes.bind sa (intCompareZero k b nv y.toNat neg (fun M s r m h => rhs M s r m h.1.1.1) (fun _ _ _ _ h => h.1.2))
  intro bn
  let overflow := x.toNat=min ∧ y.toNat=neg
  have sb := sa.and (WordAt.stable bn (fun _ => if y.toNat==neg then 1 else 0))
  apply Computes.bind sb (Computes.binary (.binary .and .flag) (by intros _ _ eq; cases eq) am bn
    (fun _ => if x.toNat==min then 1 else 0) (fun _ => if y.toNat==neg then 1 else 0) (fun _ => if decide overflow then 1 else 0)
    (fun _ _ _ _ h => h.1.2) (fun _ _ _ _ h => h.2) (fun M s r m _ => by
      change Except.ok (Eval.Value.word ((if x.toNat==min then 1 else 0) &&& (if y.toNat==neg then 1 else 0)),m) = _
      by_cases hx : x.toNat=min <;> by_cases hy : y.toNat=neg <;> simp [hx,hy,overflow]))
  intro flag
  apply Computes.choose (sb.and (WordAt.stable flag (fun _ => if decide overflow then 1 else 0))) ty flag (decide overflow)
    (fun _ _ _ _ h => WordAt.read (x := fun _ => if decide overflow then 1 else 0) h.2) (.pure _) (.primitive _ _)
  · intro yes
    have pos : 0 < k.width := by cases k <;> decide
    obtain ⟨hx,hy⟩ := of_decide_eq_true yes
    have ax : x = BitVec.intMin k.width := BitVec.eq_of_toNat_eq (hx.trans (BitVec.toNat_intMin_of_pos pos).symm)
    have by' : y = -1#k.width := BitVec.eq_of_toNat_eq (by simpa [BitVec.neg_one_eq_allOnes,neg] using hy)
    have result : (x.sdiv y).toNat = min := by rw [ax,by',BitVec.intMin_sdiv_neg_one,BitVec.toNat_intMin_of_pos pos]
    rw [result]
    exact Computes.pure mv (fun _ _ _ _ h => h.1.1.1.1.2)
  · intro no
    apply Computes.binary (.binary .sdiv ty) (by intros _ _ eq; cases eq) a b (fun _ => x.toNat) (fun _ => y.toNat) _
      (fun M s r m h => lhs M s r m h.1.1.1.1.1) (fun M s r m h => rhs M s r m h.1.1.1.1.1)
    exact fun M _ _ m _ => Eval.signed_div M.width k x y m nz (of_decide_eq_false no)

private theorem signedQuotient {P : Assertion} (stable : Stable P) (k : IntType) (signed : k.isSigned = true)
    (a b z : VarId) (x y : BitVec k.width)
    (lhs : ∀ M s r m, P M s r m → WordAt a (fun _ => x.toNat) M s r m)
    (rhs : ∀ M s r m, P M s r m → WordAt b (fun _ => y.toNat) M s r m)
    (zero : ∀ M s r m, P M s r m → WordAt z (fun _ => 0) M s r m) :
    Computes (LLVMCde.quotient (.scalar (.int k)) .sdiv a b z) P (fun _ => (x.sdiv y).toNat) := by
  let ty := NativeType.scalar (.int k)
  have emitted : LLVMCde.quotient ty .sdiv a b z = (do
      let min ← Build.literal ty 0
      let flag ← Build.primitive (.cmp .eq ty) #[b,min]
      Build.choose ty flag (pure z) (signedArm k a b)) := by
    simp [ty,LLVMCde.quotient,signed]; rfl
  rw [emitted]
  apply Computes.bind stable (Computes.literal ty 0 P)
  intro nil
  have sz := stable.and (WordAt.stable nil (fun _ => 0))
  apply Computes.bind sz (intCompareZero k b nil y.toNat 0 (fun M s r m h => rhs M s r m h.1) (fun _ _ _ _ h => h.2))
  intro flag
  have sf := sz.and (WordAt.stable flag (fun _ => if y.toNat==0 then 1 else 0))
  apply Computes.choose sf ty flag (decide (y.toNat=0))
    (fun _ _ _ _ h => by simpa using WordAt.read (x := fun _ => if y.toNat==0 then 1 else 0) h.2)
    (.pure _) (signedArmShape k a b)
  · intro yes
    have zeroY : y = 0#k.width := BitVec.eq_of_toNat_eq (of_decide_eq_true yes)
    rw [zeroY,BitVec.sdiv_zero]
    exact Computes.pure z (fun M s r m h => zero M s r m h.1.1)
  · intro no
    exact signedArmWord sf k a b x y (of_decide_eq_false no) (fun M s r m h => lhs M s r m h.1.1) (fun M s r m h => rhs M s r m h.1.1)

theorem Expression.div {k : Scalar} {a c : (Src env).Exp σ (.scalar k)} {b d : Dst.Exp σ (.scalar k)}
    (l : Expression R a b) (r : Expression R c d) : Expression R ((Src env).div a c) (Dst.div b d) := by
  cases k with
  | f32 => exact l.binary r (.binary .fdiv (.scalar .f32)) (by intros _ _ eq; cases eq) _ (fun _ => rfl) rfl (scalar_operation f32_div)
  | f64 => exact l.binary r (.binary .fdiv (.scalar .f64)) (by intros _ _ eq; cases eq) _ (fun _ => rfl) rfl (scalar_operation f64_div)
  | int k =>
    let ty := NativeType.scalar (.int k)
    let op := if k.isSigned then Binary.sdiv else .udiv
    have shape := LLVMCde.quotient_body ty op
    have tail (a b : VarId) := Build.BodyAction.bind (Build.BodyAction.literal ty 0) (shape a b)
    refine ⟨.bind l.state (fun v => .bind r.state (tail v)),fun n slots st => ?_⟩
    apply Reads.binary (Environment.stable R n slots st) (fun _ v => Operand.stable v _) (l.reads n slots st) (r.reads n slots st) tail
    intro x v y w
    let P : Assertion := fun M s r m => (Environment R n slots st M s r m ∧ Holds n slots (.scalar (.int k)) x v M s r m) ∧
      Holds n slots (.scalar (.int k)) y w M s r m
    have stable : Stable P := ((Environment.stable R n slots st).and (Operand.stable _ _)).and (Operand.stable _ _)
    apply Computes.thenReads stable (Computes.literal ty 0 P)
    intro z
    have sz := stable.and (WordAt.stable z (fun _ => 0))
    let lhs := k.toBitVec x; let rhs := k.toBitVec y
    let result := (Semantics.scalarNum (.int k)).div x y
    have representation : k.toBitVec result = (if k.isSigned then lhs.sdiv rhs else lhs / rhs) := by cases k <;> rfl
    have actual : Computes (LLVMCde.quotient ty op v w z) (fun M s r m => P M s r m ∧ WordAt z (fun _ => 0) M s r m)
        (fun _ => (k.toBitVec result).toNat) := by
      rw [representation]
      cases signed : k.isSigned with
      | true =>
        simp only [op,signed,↓reduceIte]
        exact signedQuotient sz k signed v w z lhs rhs (fun _ _ _ _ h => Holds.int_word h.1.1.2)
          (fun _ _ _ _ h => Holds.int_word h.1.2) (fun _ _ _ _ h => h.2)
      | false =>
        simp only [op,signed,Bool.false_eq_true,↓reduceIte,BitVec.toNat_udiv]
        have run := Computes.quotient sz ty (.inr ⟨k,rfl,signed⟩) false v w z lhs.toNat rhs.toNat 0
          (fun _ _ _ _ h => Holds.int_word h.1.1.2) (fun _ _ _ _ h => Holds.int_word h.1.2) (fun _ _ _ _ h => h.2)
        by_cases hy : rhs.toNat=0 <;> simpa [hy] using run
    exact Computes.value (env := env) (t := .scalar (.int k)) (n := n) (slots := slots) result actual
      (fun _ _ _ _ _ _ _ => ValueRep.scalar.mpr ((Eval.Value.decode_int_iff ..).mpr rfl)) sz

end LeanGen.LLVM.Preservation
