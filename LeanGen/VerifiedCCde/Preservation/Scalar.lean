import LeanGen.VerifiedCCde.Preservation.Result
import LeanGen.VerifiedCCde.Preservation.Binary

/-! Width-sensitive evaluation of the integer-only part of the generated C tree.
All scalar storage is unsigned, including signed integers and floating-point bits. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

def LP64 (w : World) := w.program.target = .x86_64_linux

theorem scalar_int (k : Cde.Scalar) : intTy (scalar k) = true := by
  cases k with
  | int i => cases i <;> rfl
  | _ => rfl

theorem Computes.cast {w : World} {f : Store} {a : Expr} {z : Int} {t : QualType}
    {r : Int} (h : Computes w f a z) (ty : intTy a.ty = true) {j : LeanCFrontend.IntKind}
    (dst : t = qual (.int j)) (eq : convInt w.program.target j z = r) :
    Computes w f (value t (.conv .cast a true false)) r := by
  obtain ⟨i, hi, _⟩ := intTy_ty ty
  subst t r
  exact Settles.castInt hi j h

structure Bits (w : World) (f : Store) (e : Expr) (k : Cde.Scalar) (v : BitVec k.width) : Prop where
  type : e.ty = scalar k
  val : Computes w f e v.toNat

def ScalarValue (w : World) (f : Store) (e : Expr) (k : Cde.Scalar) (x : k.denote) : Prop :=
  ∃ v, Bits w f e k v ∧ k.ofBits v.toNat = x

structure Word (w : World) (f : Store) (e : Expr) (v : BitVec 64) : Prop where
  type : e.ty = word
  val : Computes w f e v.toNat

abbrev Integer (w : World) (f : Store) (e : Expr) (k : Cde.IntType) (x : k.denote) :=
  Bits w f e (.int k) (k.toBitVec x)

variable {w : World} {f : Store} {e a b : Expr} {k : Cde.Scalar} {v : BitVec k.width}
    {x : k.denote} {i : Cde.IntType} {y : i.denote} {u z : BitVec 64}

theorem ScalarValue.evaluates (h : ScalarValue w f e k x) :
    ∃ n, Represents k x n ∧ Evaluates w f e n := by
  obtain ⟨v, h, eq⟩ := h
  exact ⟨v.toNat, ⟨v.isLt, eq⟩, h.val.evaluates⟩

theorem Integer.scalarValue (h : Integer w f e i y) : ScalarValue w f e (.int i) y := by
  refine ⟨_, h, ?_⟩
  change (Cde.Scalar.int i).ofBits (i.toBitVec y).toNat = y
  rw [← Cde.IntType.toBits_eq, Cde.Scalar.ofBits_toBits]

theorem ScalarValue.integer (h : ScalarValue w f e (.int i) y) : Integer w f e i y := by
  obtain ⟨b, hb, rfl⟩ := h
  unfold Integer
  rw [Cde.IntType.toBitVec_ofBits, BitVec.ofNat_toNat]
  have eq : b.setWidth i.width = b := BitVec.setWidth_eq _
  rw [eq]; exact hb

theorem Word.literal {n : Nat} (h : n < 2 ^ 64) :
    Word w f (VerifiedCCde.literal n) (BitVec.ofNat 64 n) := by
  refine ⟨rfl, ?_⟩
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  exact (SizeValue.literal h).val

theorem Bits.extend (target : LP64 w) (h : Bits w f e k v) :
    Word w f (cast word e) (v.setWidth 64) := by
  have bound : v.toNat < 2 ^ 64 :=
    Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) k.width_bounds.2)
  have conv : Computes w f (value word (.conv .cast e true false)) v.toNat := by
    refine Computes.cast h.val (by rw [h.type]; exact scalar_int _) (j := .ulong) rfl ?_
    rw [show w.program.target = .x86_64_linux from target]
    change (v.toNat : Int) % 2 ^ 64 = _
    rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast bound)]
  unfold cast
  rw [h.type]
  split
  · rename_i eq
    have same : scalar k = word := by
      cases k with
      | int i => cases i <;> first | rfl | contradiction
      | _ => first | rfl | contradiction
    refine ⟨h.type.trans same, ?_⟩
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt bound]
    exact h.val
  · refine ⟨rfl, ?_⟩
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt bound]
    exact conv

theorem Word.narrow (target : LP64 w) (k : Cde.Scalar) (h : Word w f e u) :
    Bits w f (cast (scalar k) e) k (u.setWidth k.width) := by
  have conv : Computes w f (value (scalar k) (.conv .cast e true false)) (u.setWidth k.width).toNat := by
    have ty : intTy e.ty = true := by rw [h.type]; rfl
    rw [BitVec.toNat_setWidth, Int.natCast_emod, Int.natCast_pow]
    have cv : ∃ j, scalar k = qual (.int j) ∧ convInt w.program.target j u.toNat = (u.toNat : Int) % 2 ^ k.width := by
      rw [show w.program.target = .x86_64_linux from target]
      cases k with
      | int i => cases i <;> exact ⟨_, rfl, rfl⟩
      | _ => exact ⟨_, rfl, rfl⟩
    obtain ⟨j, dst, eq⟩ := cv
    exact Computes.cast h.val ty dst eq
  unfold cast
  rw [h.type]
  split
  · cases k with
    | int i => cases i <;> first | exact ⟨h.type, h.val⟩ | contradiction
    | _ => first | exact ⟨h.type, h.val⟩ | contradiction
  · exact ⟨rfl, conv⟩

theorem ScalarValue.literal (target : LP64 w) (k : Cde.Scalar) (x : k.denote) :
    ScalarValue w f (cast (scalar k) (VerifiedCCde.literal (k.toBits x))) k x := by
  have small := k.toBits_lt x
  have fit : k.toBits x < 2 ^ 64 :=
    Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) k.width_bounds.2)
  refine ⟨_, Word.narrow target k (.literal fit), ?_⟩
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit, Nat.mod_eq_of_lt small,
    Cde.Scalar.ofBits_toBits]

theorem Word.arith (ha : Word w f (cast word a) u) (hb : Word w f (cast word b) z) (op : ArithOp)
    {r : Int} (result : intArith op false 64 u.toNat z.toNat = some r) :
    Computes w f (VerifiedCCde.arith op a b) r :=
  Settles.arithmetic (k := .unsigned 64) rfl ha.val hb.val result

end LeanGen.VerifiedCCde.Preservation
