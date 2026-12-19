import LeanGen.VerifiedCCde.Preservation.Pure
import LeanGen.VerifiedCCde.Preservation.Logical

/-! Total Cde division and remainder. The C tree checks the divisor first and
only executes signed arithmetic when the quotient fits. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

variable {w : World} {f : Store} {a b p : Expr} {k : Cde.Scalar} {v u : BitVec k.width}

private def answer {n : Nat} (signed rem : Bool) (x y : BitVec n) :=
  if signed then (if rem then x.srem y else x.sdiv y)
  else (if rem then x % y else x / y)

private theorem quotient_fits {n : Nat} {x y : BitVec n} (le : n ≤ 64)
    (ok : x ≠ BitVec.intMin n ∨ y ≠ -1#n) : FitsSigned 64 (x.toInt.tdiv y.toInt) := by
  let z := (x.sdiv y).signExtend 64
  have eq : z.toInt = x.toInt.tdiv y.toInt := by
    rw [BitVec.toInt_signExtend_of_le le, BitVec.toInt_sdiv_of_ne_or_ne _ _ ok]
  rw [← eq]
  have low := BitVec.toInt_intMin_le z
  rw [BitVec.toInt_intMin_of_pos (by decide : 0 < 64)] at low
  exact ⟨low, BitVec.toInt_lt⟩

private theorem eq_lit (target : LP64 w) (h : Bits w f a k v) (z : BitVec k.width) :
    Flag w f (cmp .eq a (literal z.toNat)) (decide (v = z)) := by
  have fit : z.toNat < 2 ^ 64 := BitVec.toNat_lt_twoPow_of_le k.width_bounds.2
  have c : Word w f (cast word (literal z.toNat)) (BitVec.ofNat 64 z.toNat) := Word.literal fit
  have eq := Word.compare .eq (h.extend target) c
  rw [BitVec.toNat_setWidth_of_le k.width_bounds.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit] at eq
  simpa [cmpNum, Int.ofNat_inj, BitVec.toNat_inj] using eq

private def overflow (k : Cde.Scalar) (a b : Expr) :=
  value flag (.logAnd (cmp .eq a (literal (2 ^ (k.width - 1))))
    (cmp .eq b (literal (2 ^ k.width - 1))))

private theorem overflow_flag (target : LP64 w) (l : Bits w f a k v) (r : Bits w f b k u) :
    Flag w f (overflow k a b) (decide (v = BitVec.intMin k.width ∧ u = -1#k.width)) := by
  have c := eq_lit target l (BitVec.intMin _)
  have d := eq_lit target r (-1#k.width)
  rw [BitVec.toNat_intMin_of_pos k.width_bounds.1] at c
  rw [BitVec.neg_one_eq_allOnes, BitVec.toNat_allOnes] at d
  refine ⟨rfl, ?_⟩
  have test := Settles.logicalGuard false c.val (fun _ => d.val)
  by_cases hv : v = BitVec.intMin k.width <;>
    simpa [hv, overflow, logical, BitVec.neg_one_eq_allOnes, Computes] using test

/-- Only the chosen operand needs to evaluate. The first determines the C type. -/
theorem Word.conditional {c : Bool} {v : BitVec 64} (test : Flag w f p c)
    (ta : a.ty = word) (chosen : Word w f (if c then a else b) v) :
    Word w f (VerifiedCCde.conditional p a b) v := by
  refine ⟨ta, Settles.cond ?_ test.val chosen.val⟩
  rw [ta]
  intro h; cases h

private theorem signed_safe (target : LP64 w) (l : Bits w f a k v) (r : Bits w f b k u)
    (rem : Bool) (ne : u ≠ 0) (ok : v ≠ BitVec.intMin k.width ∨ u ≠ -1#k.width) :
    Word w f (cast word (value signed (.arith (if rem then .rem else .div) (.signed 64)
      (signExtend k a) (signExtend k b) false))) ((answer true rem v u).signExtend 64) := by
  have fit := quotient_fits k.width_bounds.2 ok
  have nz : u.toInt ≠ 0 := by
    intro eq
    exact ne (BitVec.eq_of_toInt_eq (eq.trans BitVec.toInt_zero.symm))
  let z := (answer true rem v u).signExtend 64
  have div : intArith (if rem then .rem else .div) true 64 v.toInt u.toInt = some z.toInt := by
    unfold z
    rw [BitVec.toInt_signExtend_of_le k.width_bounds.2]
    cases rem
    · simp only [answer, ↓reduceIte, Bool.false_eq_true, BitVec.toInt_sdiv_of_ne_or_ne _ _ ok]
      exact intArith_div_signed nz fit
    · simp only [answer, ↓reduceIte, BitVec.toInt_srem]
      exact intArith_rem_signed nz fit
  have comp := Settles.arithmetic (ty := signed) (k := .signed 64) rfl
    (l.signExtend target).2 (r.signExtend target).2 div
  refine ⟨rfl, Computes.cast (j := .ulong) (t := word) (r := z.toNat) comp rfl rfl ?_⟩
  rw [show w.program.target = .x86_64_linux from target]
  exact BitVec.toInt_emod_two_pow z

private def Reduced {n : Nat} (w : World) (f : Store) (a : Expr) (x : BitVec n) :=
  ∃ t, Word w f a t ∧ t.setWidth n = x

private theorem unsigned_safe (target : LP64 w) (l : Bits w f a k v) (r : Bits w f b k u)
    (rem : Bool) (ne : u ≠ 0) :
    Reduced w f (arith (if rem then .rem else .div) a b) (answer false rem v u) := by
  let x := v.setWidth 64
  let y := u.setWidth 64
  have nz : (y.toNat : Int) ≠ 0 := by
    unfold y
    rw [BitVec.toNat_setWidth_of_le k.width_bounds.2]
    intro h
    exact ne (BitVec.eq_of_toNat_eq (by simp; omega))
  refine ⟨answer false rem x y, ⟨rfl, Word.arith (l.extend target) (r.extend target) _ ?_⟩, ?_⟩
  · cases rem
    · simp only [answer, ↓reduceIte, Bool.false_eq_true, BitVec.toNat_udiv, Int.natCast_ediv]
      exact intArith_div_unsigned nz
    · simp only [answer, ↓reduceIte, Bool.false_eq_true, BitVec.toNat_umod, Int.natCast_emod]
      exact intArith_rem_unsigned nz
  · cases rem
    · exact Native.unsigned_div k.width_bounds.2 v u
    · exact Native.unsigned_rem k.width_bounds.2 v u

private theorem Reduced.conditional {c : Bool} (test : Flag w f p c)
    (ta : a.ty = word) (chosen : Reduced w f (if c then a else b) v) :
    Reduced w f (VerifiedCCde.conditional p a b) v := by
  obtain ⟨_, val, eq⟩ := chosen
  exact ⟨_, Word.conditional test ta val, eq⟩

private theorem low (target : LP64 w) (h : Bits w f a k v) :
    Reduced w f (cast word a) v := by
  refine ⟨_, h.extend target, ?_⟩
  rw [BitVec.setWidth_setWidth_of_le _ k.width_bounds.2, BitVec.setWidth_eq]

private theorem zero (k : Cde.Scalar) : Reduced w f (literal 0) (0#k.width) :=
  ⟨0#64, Word.literal (by decide), by simp⟩

private theorem signed_nonzero (target : LP64 w) (l : Bits w f a k v) (r : Bits w f b k u)
    (rem : Bool) (ne : u ≠ 0) :
    Reduced w f (conditional (overflow k a b) (if rem then literal 0 else cast word a)
      (cast word (value signed (.arith (if rem then .rem else .div) (.signed 64)
        (signExtend k a) (signExtend k b) false)))) (answer true rem v u) := by
  refine Reduced.conditional (k := k) (overflow_flag target l r) ?_ ?_
  · cases rem
    · exact (l.extend target).type
    · rfl
  by_cases special : v = BitVec.intMin k.width ∧ u = -1#k.width
  · simp only [decide_eq_true special, ↓reduceIte]
    cases rem
    · have eq : answer true false v u = v := by
        rw [special.1, special.2]; exact BitVec.intMin_sdiv_neg_one
      rw [eq]; exact low target l
    · have eq : answer true true v u = 0 := by
        apply BitVec.srem_zero_of_dvd
        simp [special.2, BitVec.neg_one_eq_allOnes, k.width_bounds.1]
      rw [eq]; exact zero k
  · simp only [decide_eq_false special, Bool.false_eq_true, ↓reduceIte]
    have ok : v ≠ BitVec.intMin k.width ∨ u ≠ -1#k.width := by
      by_cases h : v = BitVec.intMin k.width
      · exact .inr (fun eq => special ⟨h, eq⟩)
      · exact .inl h
    refine ⟨_, signed_safe target l r rem ne ok, ?_⟩
    rw [← BitVec.signExtend_eq_setWidth_of_le _ k.width_bounds.2, BitVec.signExtend,
      BitVec.toInt_signExtend_of_le k.width_bounds.2, BitVec.ofInt_toInt]

private theorem divide_bits (target : LP64 w) (l : Bits w f a k v) (r : Bits w f b k u)
    (rem : Bool) : Bits w f (divide k rem a b) k (answer (isSigned k) rem v u) := by
  let atZero := if rem then cast word a else literal 0
  let op := if rem then ArithOp.rem else .div
  let regular := if isSigned k then
      conditional (overflow k a b) (if rem then literal 0 else cast word a)
        (cast word (value signed (.arith op (.signed 64) (signExtend k a) (signExtend k b) false)))
    else arith op a b
  have guard : Flag w f (cmp .eq b (literal 0)) (decide (u = 0)) := eq_lit target r 0
  have ty : atZero.ty = word := by
    unfold atZero
    split
    · exact (l.extend target).type
    · rfl
  have result : Reduced w f (conditional (cmp .eq b (literal 0)) atZero regular)
      (answer (isSigned k) rem v u) := by
    refine Reduced.conditional (k := k) guard ty ?_
    by_cases h : u = 0
    · simp only [decide_eq_true h, ↓reduceIte]
      cases rem
      · have eq : answer (isSigned k) false v u = 0 := by
          simp [h, answer, BitVec.sdiv_zero, BitVec.udiv_zero]
        rw [eq]; exact zero k
      · have eq : answer (isSigned k) true v u = v := by simp [h, answer, BitVec.umod_zero]
        rw [eq]; exact low target l
    · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
      unfold regular
      split
      · rename_i sg; rw [sg]; exact signed_nonzero target l r rem h
      · rename_i sg; rw [Bool.eq_false_iff.mpr sg]; exact unsigned_safe target l r rem h
  obtain ⟨_, value, eq⟩ := result
  rw [← eq]
  exact Word.narrow target k value

variable {i : Cde.IntType}

theorem Integer.div {x y : i.denote} (target : LP64 w) (l : Integer w f a i x) (r : Integer w f b i y) :
    Integer w f (divide (.int i) false a b) i ((Semantics.scalarNum (.int i)).div x y) := by
  have h := divide_bits target l r false
  cases i <;> exact h

theorem Integer.mod {x y : i.denote} (target : LP64 w) (l : Integer w f a i x) (r : Integer w f b i y) :
    Integer w f (divide (.int i) true a b) i (Semantics.intMod i x y) := by
  have h := divide_bits target l r true
  cases i <;> exact h

variable {env : Cde.Dim.Env} {ρ : Cde.Region} {P : Invariant (ρ.denoteIn env)}
  {x y : (Source env).Exp ρ (.scalar (.int i))} {s t : Exp ρ (.scalar (.int i))}

theorem ScalarExpr.div (target : LP64 w) (l : ScalarExpr w P x s) (r : ScalarExpr w P y t) :
    ScalarExpr w P ((Source env).div x y) (backend.div s t) :=
  PureValue.binary l r (Semantics.scalarNum (.int i)).div (divide (.int i) false)
    (fun _ _ _ _ _ v u => Integer.scalarValue (Integer.div target v.integer u.integer))

theorem ScalarExpr.mod (target : LP64 w) (l : ScalarExpr w P x s) (r : ScalarExpr w P y t) :
    ScalarExpr w P ((Source env).mod x y) (backend.mod s t) :=
  PureValue.binary l r (Semantics.intMod i) (divide (.int i) true)
    (fun _ _ _ _ _ v u => Integer.scalarValue (Integer.mod target v.integer u.integer))

end LeanGen.VerifiedCCde.Preservation
