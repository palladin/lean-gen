import LeanGen.VerifiedCCde.Preservation.Division

/-! A size has a natural number meaning. The guard must agree with the
unbounded comparison even when the requested size exceeds a machine word. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

variable {w : World} {f : Store} {a b c p : Expr} {x y limit : Nat}

theorem SizeValue.nat (h : SizeValue w f a x) : x.toUInt64.toNat = x :=
  Nat.mod_eq_of_lt h.fits

theorem SizeValue.integer (h : SizeValue w f a x) : Integer w f a .u64 x.toUInt64 := by
  refine ⟨h.type, ?_⟩
  change Computes w f a x.toUInt64.toNat
  rw [h.nat]
  exact h.val

theorem SizeValue.ofInteger {x : UInt64} (h : Integer w f a .u64 x) :
    SizeValue w f a x.toNat := ⟨h.type, h.val, x.toNat_lt⟩

theorem SizeValue.ofByte {x : UInt8} (target : LP64 w) (h : Integer w f a .u8 x) :
    SizeValue w f (cast word a) x.toNat := by
  have v := Integer.extend target h
  refine ⟨v.type, ?_, Nat.lt_trans x.toNat_lt (by decide)⟩
  have val := v.val
  rw [BitVec.toNat_setWidth_of_le (by decide : Cde.IntType.u8.width ≤ 64)] at val
  exact val

theorem SizeValue.div (target : LP64 w) (l : SizeValue w f a x) (r : SizeValue w f b y) :
    SizeValue w f (divide .u64 false a b) (x / y) := by
  have h := ofInteger (Integer.div target l.integer r.integer)
  change SizeValue _ _ _ (x.toUInt64 / y.toUInt64).toNat at h
  rw [UInt64.toNat_div, l.nat, r.nat] at h
  exact h

theorem SizeValue.mod (target : LP64 w) (l : SizeValue w f a x) (r : SizeValue w f b y) :
    SizeValue w f (divide .u64 true a b) (x % y) := by
  have h := ofInteger (Integer.mod target l.integer r.integer)
  change SizeValue _ _ _ (x.toUInt64 % y.toUInt64).toNat at h
  rw [UInt64.toNat_mod, l.nat, r.nat] at h
  exact h

theorem SizeValue.le (l : SizeValue w f a x) (r : SizeValue w f b y) :
    Flag w f (cmp .le a b) (decide (x ≤ y)) := by
  refine ⟨rfl, ?_⟩
  simpa only [cmpNum, Int.ofNat_le] using l.cmpOp r .le

theorem SizeValue.less (l : SizeValue w f a x) (r : SizeValue w f b y) :
    Flag w f (cmp .lt a b) (decide (x < y)) := by
  refine ⟨rfl, ?_⟩
  simpa only [cmpNum, Int.ofNat_lt] using l.cmpOp r .lt

theorem SizeValue.equal (l : SizeValue w f a x) (r : SizeValue w f b y) :
    Flag w f (cmp .eq a b) (x == y) := by
  refine ⟨rfl, ?_⟩
  have eq : (x == y) = decide (x = y) := by cases h : (x == y) <;> simp_all
  rw [eq]
  simpa [cmpNum, Int.ofNat_inj] using l.cmpOp r .eq

theorem SizeValue.sub (l : SizeValue w f a x) (r : SizeValue w f b y) (le : y ≤ x) :
    SizeValue w f (arith .sub a b) (x - y) := by
  have fit := l.fits
  refine l.arithmetic r .sub (by omega) ?_
  change _ = some ((x - y : Nat) : Int)
  rw [intArith_sub_unsigned, Int.emod_eq_of_lt (by omega) (by omega), Int.ofNat_sub le]

theorem SizeValue.add (l : SizeValue w f a x) (r : SizeValue w f b y) (fit : x + y < 2 ^ 64) :
    SizeValue w f (arith .add a b) (x + y) := by
  refine l.arithmetic r .add fit ?_
  change _ = some ((x + y : Nat) : Int)
  rw [intArith_add_unsigned, Int.emod_eq_of_lt (by omega) (by omega), Int.natCast_add]

theorem SizeValue.mul (l : SizeValue w f a x) (r : SizeValue w f b y) (fit : x * y < 2 ^ 64) :
    SizeValue w f (arith .mul a b) (x * y) := by
  refine l.arithmetic r .mul fit ?_
  change _ = some ((x * y : Nat) : Int)
  rw [intArith_mul_unsigned, Int.natCast_mul]
  rw [Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le (x * y)) (by exact_mod_cast fit)]

theorem SizeValue.quotient (l : SizeValue w f a x) (r : SizeValue w f b y) (ne : y ≠ 0) :
    SizeValue w f (arith .div a b) (x / y) := by
  refine l.arithmetic r .div (Nat.lt_of_le_of_lt (Nat.div_le_self x y) l.fits) ?_
  change _ = some ((x / y : Nat) : Int)
  rw [intArith_div_unsigned (by omega), Int.natCast_ediv]

theorem SizeValue.conditional {guard : Bool} (test : Flag w f p guard) (ty : a.ty = word)
    (chosen : SizeValue w f (if guard then a else b) x) :
    SizeValue w f (VerifiedCCde.conditional p a b) x := by
  refine ⟨ty, Settles.cond ?_ test.val chosen.val, chosen.fits⟩
  rw [ty]
  intro h; cases h

private theorem add_guard (l : SizeValue w f a x) (r : SizeValue w f b y) (bound : SizeValue w f c limit) :
    Flag w f (sizeGuard false a b c) (decide (x + y ≤ limit)) := by
  refine ⟨rfl, ?_⟩
  have guard := l.le bound
  have reduction : (if decide (x ≤ limit) = false then false else decide (y ≤ limit - x)) =
      decide (x + y ≤ limit) := by
    by_cases h : x ≤ limit
    · simp [h, show y ≤ limit - x ↔ x + y ≤ limit by omega]
    · simp [h, show ¬ x + y ≤ limit by omega]
  rw [← reduction]
  refine Settles.logicalGuard false guard.val ?_
  intro h
  have le : x ≤ limit := by simpa using h
  exact (r.le (bound.sub l le)).val

private theorem mul_guard (l : SizeValue w f a x) (r : SizeValue w f b y) (bound : SizeValue w f c limit) :
    Flag w f (sizeGuard true a b c) (decide (x * y ≤ limit)) := by
  refine ⟨rfl, ?_⟩
  have guard := r.equal (SizeValue.literal (x := 0) (by decide))
  have reduction : (if (y == 0) = true then true else decide (x ≤ limit / y)) =
      decide (x * y ≤ limit) := by
    by_cases h : y = 0
    · simp [h]
    · simp [h, Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero h)]
  rw [← reduction]
  refine Settles.logicalGuard true guard.val ?_
  intro h
  have ne : y ≠ 0 := by simpa using h
  exact (l.le (bound.quotient r ne)).val

def requested (multiply : Bool) (x y : Nat) := if multiply then x * y else x + y

theorem SizeValue.guard (multiply : Bool)
    (l : SizeValue w f a x) (r : SizeValue w f b y) (bound : SizeValue w f c limit) :
    Flag w f (sizeGuard multiply a b c) (decide (requested multiply x y ≤ limit)) := by
  cases multiply
  · exact add_guard l r bound
  · exact mul_guard l r bound

theorem SizeValue.within (multiply : Bool)
    (l : SizeValue w f a x) (r : SizeValue w f b y) (bound : SizeValue w f c limit)
    (ok : requested multiply x y ≤ limit) :
    SizeValue w f (arith (if multiply then .mul else .add) a b) (requested multiply x y) := by
  have fit := Nat.lt_of_le_of_lt ok bound.fits
  cases multiply
  · exact l.add r fit
  · exact l.mul r fit

theorem SizeValue.clamp (multiply : Bool)
    (l : SizeValue w f a x) (r : SizeValue w f b y) (bound : SizeValue w f c limit) :
    SizeValue w f (VerifiedCCde.conditional (sizeGuard multiply a b c)
      (arith (if multiply then .mul else .add) a b) c) (min (requested multiply x y) limit) := by
  refine conditional (guard multiply l r bound) rfl ?_
  by_cases ok : requested multiply x y ≤ limit
  · simp only [decide_eq_true ok, ↓reduceIte, Nat.min_eq_left ok]
    exact within multiply l r bound ok
  · simp only [decide_eq_false ok, Bool.false_eq_true, ↓reduceIte, Nat.min_eq_right (Nat.le_of_not_ge ok)]
    exact bound

end LeanGen.VerifiedCCde.Preservation
