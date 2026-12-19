import LeanGen.VerifiedCCde.Preservation.Scalar
import LeanGen.WordArithmetic

/-! All eight integer types compute in the unsigned C word type and narrow
back to the source width. This also handles overflow of signed Cde operands. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

abbrev Binary := BitVec 64 → BitVec 64 → BitVec 64

def WordOp (op : ArithOp) (fn : Binary) : Prop :=
  ∀ x y, intArith op false 64 x.toNat y.toNat = some ((fn x y).toNat : Int)

theorem WordOp.add : WordOp .add (· + ·) := by
  intro x y
  rw [intArith_add_unsigned, BitVec.toNat_add, Int.natCast_emod, Int.natCast_add, Int.natCast_pow]
  rfl

theorem WordOp.sub : WordOp .sub (· - ·) := by
  intro x y
  rw [intArith_sub_unsigned, BitVec.toNat_sub, Int.natCast_emod]
  congr 1
  rw [Int.natCast_add, Int.natCast_sub (Nat.le_of_lt y.isLt), Int.natCast_pow]
  omega

theorem WordOp.mul : WordOp .mul (· * ·) := by
  intro x y
  rw [intArith_mul_unsigned, BitVec.toNat_mul, Int.natCast_emod, Int.natCast_mul, Int.natCast_pow]
  rfl

theorem WordOp.and : WordOp .bitAnd (· &&& ·) := by
  intro x y
  simp [intArith, BitVec.ofInt_natCast]

theorem WordOp.or : WordOp .bitOr (· ||| ·) := by
  intro x y
  simp [intArith, BitVec.ofInt_natCast]

theorem WordOp.xor : WordOp .bitXor (· ^^^ ·) := by
  intro x y
  simp [intArith, BitVec.ofInt_natCast]

variable {w : World} {f : Store} {a b : Expr} {i : Cde.IntType} {x y : i.denote}
    {u v : BitVec 64} {op : ArithOp} {fn : Binary}

theorem Word.combine (rule : WordOp op fn) (l : Word w f (cast word a) u)
    (r : Word w f (cast word b) v) : Word w f (VerifiedCCde.arith op a b) (fn u v) :=
  ⟨rfl, Word.arith l r op (rule u v)⟩

theorem Integer.extend (target : LP64 w) (h : Integer w f a i x) :
    Word w f (cast word a) ((i.toBitVec x).setWidth 64) :=
  Bits.extend target h

theorem Integer.combine (target : LP64 w) (rule : WordOp op fn)
    (l : Integer w f a i x) (r : Integer w f b i y) {result : i.denote}
    (eq : (fn ((i.toBitVec x).setWidth 64) ((i.toBitVec y).setWidth 64)).setWidth i.width =
      i.toBitVec result) :
    Integer w f (cast (scalar (.int i)) (arith op a b)) i result := by
  unfold Integer
  rw [← eq]
  exact Word.narrow target _ (Word.combine rule (Integer.extend target l) (Integer.extend target r))

private theorem narrow {i : Cde.IntType} (x : BitVec i.width) :
    (x.setWidth 64).setWidth i.width = x := by
  rw [BitVec.setWidth_setWidth_of_le _ (show i.width ≤ 64 from (Cde.Scalar.int i).width_bounds.2),
    BitVec.setWidth_eq]

theorem Integer.add (target : LP64 w) (l : Integer w f a i x) (r : Integer w f b i y) :
    Integer w f (cast (scalar (.int i)) (arith .add a b)) i
      ((Semantics.scalarNum (.int i)).add x y) := by
  apply Integer.combine target WordOp.add l r
  rw [BitVec.setWidth_add _ _ (show i.width ≤ 64 from (Cde.Scalar.int i).width_bounds.2),
    narrow, narrow]
  cases i <;> rfl

theorem Integer.sub (target : LP64 w) (l : Integer w f a i x) (r : Integer w f b i y) :
    Integer w f (cast (scalar (.int i)) (arith .sub a b)) i
      ((Semantics.scalarNum (.int i)).sub x y) := by
  apply Integer.combine target WordOp.sub l r
  rw [Native.setWidth_sub (show i.width ≤ 64 from (Cde.Scalar.int i).width_bounds.2),
    narrow, narrow]
  cases i <;> rfl

theorem Integer.mul (target : LP64 w) (l : Integer w f a i x) (r : Integer w f b i y) :
    Integer w f (cast (scalar (.int i)) (arith .mul a b)) i
      ((Semantics.scalarNum (.int i)).mul x y) := by
  apply Integer.combine target WordOp.mul l r
  rw [BitVec.setWidth_mul _ _ (show i.width ≤ 64 from (Cde.Scalar.int i).width_bounds.2),
    narrow, narrow]
  cases i <;> rfl

theorem Integer.neg (target : LP64 w) (l : Integer w f a i x) :
    Integer w f (cast (scalar (.int i)) (arith .sub (literal 0) a)) i
      ((Semantics.scalarNum (.int i)).neg x) := by
  have zero : Word w f (cast word (literal 0)) 0 := Word.literal (n := 0) (by decide)
  have diff := Word.combine WordOp.sub zero (Integer.extend target l)
  have eq : (0#64 - (i.toBitVec x).setWidth 64).setWidth i.width =
      i.toBitVec ((Semantics.scalarNum (.int i)).neg x) := by
    rw [Native.setWidth_sub (show i.width ≤ 64 from (Cde.Scalar.int i).width_bounds.2),
      BitVec.setWidth_zero, narrow, BitVec.zero_sub]
    cases i <;> rfl
  unfold Integer
  rw [← eq]
  exact Word.narrow target _ diff

theorem Integer.and (target : LP64 w) (l : Integer w f a i x) (r : Integer w f b i y) :
    Integer w f (bits (k := i) .and a b) i (Semantics.bitwise (k := i) .and x y) := by
  apply Integer.combine target WordOp.and l r
  rw [BitVec.setWidth_and, narrow, narrow]
  cases i <;> rfl

theorem Integer.or (target : LP64 w) (l : Integer w f a i x) (r : Integer w f b i y) :
    Integer w f (bits (k := i) .or a b) i (Semantics.bitwise (k := i) .or x y) := by
  apply Integer.combine target WordOp.or l r
  rw [BitVec.setWidth_or, narrow, narrow]
  cases i <;> rfl

theorem Integer.xor (target : LP64 w) (l : Integer w f a i x) (r : Integer w f b i y) :
    Integer w f (bits (k := i) .xor a b) i (Semantics.bitwise (k := i) .xor x y) := by
  apply Integer.combine target WordOp.xor l r
  rw [BitVec.setWidth_xor, narrow, narrow]
  cases i <;> rfl

end LeanGen.VerifiedCCde.Preservation
