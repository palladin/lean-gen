import LeanGen.VerifiedCCde.Preservation.Compare

/-! Masking shift counts keeps all C shifts defined. The arithmetic right shift
uses the signed 64-bit value and then restores the unsigned storage type. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

variable {w : World} {f : Store} {a b : Expr} {i : Cde.IntType} {x y : i.denote}

theorem Word.mask {v : BitVec 64} (h : Word w f (cast word b) v) :
    Computes w f (VerifiedCCde.arith .bitAnd b (VerifiedCCde.literal 63)) ((v.toNat % 64 : Nat) : Int) := by
  have c : Word w f (cast word (VerifiedCCde.literal 63)) 63#64 :=
    Word.literal (n := 63) (by decide)
  have m := (Word.combine WordOp.and h c).val
  have eq : (v &&& 63#64).toNat = v.toNat % 64 := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod v.toNat 6
  rw [eq] at m
  exact m

theorem Integer.shl {x y : UInt64} (l : Integer w f a .u64 x) (r : Integer w f b .u64 y) :
    Integer w f (bits .shl a b) .u64 (Semantics.bitwise .shl x y) := by
  have count : Word w f (cast word b) y.toBitVec := by
    unfold cast
    rw [r.type]
    exact ⟨r.type, r.val⟩
  refine ⟨rfl, ?_⟩
  have ha : Word w f (cast word a) x.toBitVec := by
    unfold cast
    rw [l.type]
    exact ⟨l.type, l.val⟩
  refine Settles.arithmetic (op := .shl) (ty := word) (k := .unsigned 64) (s := false)
    (width := 64) (z := (x <<< y).toNat) rfl ha.val count.mask ?_
  change intArith .shl false 64 x.toNat (y.toNat % 64 : Nat) = some ((x <<< y).toNat : Int)
  rw [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq, Int.natCast_emod (x.toNat * _) _,
    Int.natCast_mul, Int.natCast_pow]
  simp only [intArith, Int.toNat_natCast]
  split
  · omega
  · rfl

theorem Integer.shr {x y : UInt64} (l : Integer w f a .u64 x) (r : Integer w f b .u64 y) :
    Integer w f (bits .shr a b) .u64 (Semantics.bitwise .shr x y) := by
  have count : Word w f (cast word b) y.toBitVec := by
    unfold cast
    rw [r.type]
    exact ⟨r.type, r.val⟩
  refine ⟨rfl, ?_⟩
  have ha : Word w f (cast word a) x.toBitVec := by
    unfold cast
    rw [l.type]
    exact ⟨l.type, l.val⟩
  refine Settles.arithmetic (op := .shr) (ty := word) (k := .unsigned 64) (s := false)
    (width := 64) (z := (x >>> y).toNat) rfl ha.val count.mask ?_
  change intArith .shr false 64 x.toNat (y.toNat % 64 : Nat) = some ((x >>> y).toNat : Int)
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, Int.natCast_ediv, Int.natCast_pow]
  simp only [intArith, Int.toNat_natCast]
  split
  · omega
  · rfl

theorem Integer.sar {x y : Int64} (target : LP64 w) (l : Integer w f a .i64 x)
    (r : Integer w f b .i64 y) :
    Integer w f (bits .sar a b) .i64 (Semantics.bitwise .sar x y) := by
  have count : Word w f (cast word b) y.toBitVec := by
    unfold cast
    rw [r.type]
    exact ⟨r.type, r.val⟩
  have sign : Computes w f (cast signed a) x.toBitVec.toInt :=
    Bits.sign target l
  let e := value signed (.arith .shr (.signed 64) (cast signed a) (arith .bitAnd b (literal 63)) false)
  let result := x.toBitVec.sshiftRight (y.toBitVec.toNat % 64)
  have he : Computes w f e result.toInt := by
    refine Settles.arithmetic (op := .shr) (ty := signed) (k := .signed 64) (s := true)
      (width := 64) (z := result.toInt) rfl sign count.mask ?_
    change intArith .shr true 64 x.toBitVec.toInt (y.toBitVec.toNat % 64 : Nat) = _
    unfold result
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
    simp only [intArith, Int.toNat_natCast]
    split
    · omega
    · rfl
  refine ⟨rfl, ?_⟩
  refine Computes.cast (t := word) (j := .ulong) (r := result.toNat) he rfl rfl ?_
  rw [show w.program.target = .x86_64_linux from target]
  exact BitVec.toInt_emod_two_pow result

theorem Integer.bitwise (target : LP64 w) (op : Cde.BitOp i)
    (l : Integer w f a i x) (r : Integer w f b i y) :
    Integer w f (bits op a b) i (Semantics.bitwise op x y) := by
  cases op with
  | and => exact Integer.and target l r
  | or => exact Integer.or target l r
  | xor => exact Integer.xor target l r
  | shl => exact Integer.shl l r
  | shr => exact Integer.shr l r
  | sar => exact Integer.sar target l r

end LeanGen.VerifiedCCde.Preservation
