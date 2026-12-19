import LeanGen.VerifiedCCde.Preservation.Integer

/-! Integer comparisons use either zero extension or sign extension before the
64-bit C comparison. The stored bits themselves never have a signed C type. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

structure Flag (w : World) (f : Store) (e : Expr) (b : Bool) : Prop where
  type : e.ty = flag
  val : Computes w f e (flagValue b)

variable {w : World} {f : Store} {a b : Expr} {i : Cde.IntType} {x y : i.denote}
    {k : Cde.Scalar} {v : BitVec k.width}

theorem Flag.evaluates {p : Bool} (h : Flag w f a p) : Evaluates w f a (flagValue p) :=
  h.val.evaluates

theorem Bits.sign (target : LP64 w) (h : Bits w f a k v) :
    Computes w f (cast (integer k.width true) a) v.toInt := by
  have diff : (integer k.width true).same (scalar k) = false := by
    cases k with
    | int i => cases i <;> rfl
    | _ => rfl
  unfold cast
  rw [h.type, diff]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have ty : intTy a.ty = true := by rw [h.type]; exact scalar_int _
  have eq : wrapS k.width v.toNat = v.toInt := by
    rw [wrapS, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have cv : ∃ j, integer k.width true = qual (.int j) ∧ convInt w.program.target j v.toNat = v.toInt := by
    rw [show w.program.target = .x86_64_linux from target, ← eq]
    cases k with
    | int i => cases i <;> exact ⟨_, rfl, rfl⟩
    | _ => exact ⟨_, rfl, rfl⟩
  obtain ⟨j, dst, val⟩ := cv
  exact Computes.cast h.val ty dst val

theorem Bits.signExtend (target : LP64 w) (h : Bits w f a k v) :
    (VerifiedCCde.signExtend k a).ty = signed ∧
    Computes w f (VerifiedCCde.signExtend k a) v.toInt := by
  let e := cast (integer k.width true) a
  have ty : e.ty = integer k.width true := by
    unfold e cast
    split <;> rename_i eq
    · rw [h.type] at eq
      cases k with
      | int i => cases i <;> contradiction
      | _ => contradiction
    · rfl
  have val : Computes w f e v.toInt := h.sign target
  change (cast signed e).ty = _ ∧ Computes w f (cast signed e) _
  unfold cast
  rw [ty]
  split
  · refine ⟨ty.trans ?_, val⟩
    cases k with
    | int i => cases i <;> first | rfl | contradiction
    | _ => first | rfl | contradiction
  refine ⟨rfl, ?_⟩
  have isInt : intTy e.ty = true := by
    rw [ty]
    cases k with
    | int i => cases i <;> rfl
    | _ => rfl
  refine Computes.cast val isInt (j := .long) rfl ?_
  rw [show w.program.target = .x86_64_linux from target]
  exact BitVec.toInt_signExtend_of_le k.width_bounds.2

theorem Word.compare {u z : BitVec 64} (op : CmpOp) (l : Word w f (cast word a) u)
    (r : Word w f (cast word b) z) :
    Flag w f (cmp op a b) (cmpNum op u.toNat z.toNat) := by
  refine ⟨rfl, ?_⟩
  exact Settles.comparison (k := .unsigned 64) (i := .ulong) op rfl (by rw [l.type]; rfl) l.val r.val

theorem Integer.compare (target : LP64 w) (op : CmpOp) (l : Integer w f a i x) (r : Integer w f b i y) :
    Flag w f (VerifiedCCde.compare op (.int i) a b) (cmpNum op (i.toInt x) (i.toInt y)) := by
  unfold VerifiedCCde.compare
  split
  · obtain ⟨ta, va⟩ := Bits.signExtend target l
    obtain ⟨_, vb⟩ := Bits.signExtend target r
    have cmp := Settles.comparison (k := .signed 64) (i := .long) op rfl (by rw [ta]; rfl) va vb
    cases i <;> first | exact ⟨rfl, cmp⟩ | contradiction
  · have cmp := Word.compare op (Integer.extend target l) (Integer.extend target r)
    have wide (z : i.denote) :
        ((i.toBitVec z).setWidth 64).toNat = (i.toBitVec z).toNat := by
      exact BitVec.toNat_setWidth_of_le (Cde.Scalar.int i).width_bounds.2
    rw [wide, wide] at cmp
    cases i <;> first | exact cmp | contradiction

theorem Integer.lt (target : LP64 w) (l : Integer w f a i x) (r : Integer w f b i y) :
    Flag w f (VerifiedCCde.compare .lt (.int i) a b) ((Semantics.scalarNum (.int i)).lt x y) := by
  have h := Integer.compare target .lt l r
  have eq : cmpNum .lt (i.toInt x) (i.toInt y) = (Semantics.scalarNum (.int i)).lt x y := by
    cases i <;> simp [cmpNum, Cde.IntType.toInt] <;> rfl
  rw [eq] at h
  exact h

theorem Integer.gt (target : LP64 w) (l : Integer w f a i x) (r : Integer w f b i y) :
    Flag w f (VerifiedCCde.compare .gt (.int i) a b) ((Semantics.scalarNum (.int i)).gt x y) := by
  have h := Integer.compare target .gt l r
  have eq : cmpNum .gt (i.toInt x) (i.toInt y) = (Semantics.scalarNum (.int i)).gt x y := by
    cases i <;> simp [cmpNum, Cde.IntType.toInt] <;> rfl
  rw [eq] at h
  exact h

theorem Integer.equal (target : LP64 w) (l : Integer w f a i x) (r : Integer w f b i y) :
    Flag w f (VerifiedCCde.compare .eq (.int i) a b) ((Semantics.scalarNum (.int i)).equal x y) := by
  have h := Integer.compare target .eq l r
  have eq : cmpNum .eq (i.toInt x) (i.toInt y) = (Semantics.scalarNum (.int i)).equal x y := by
    have inj : i.toInt x = i.toInt y ↔ x = y := by
      refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
      have bits : (Cde.Scalar.int i).toBits x = (Cde.Scalar.int i).toBits y := by
        simp only [Cde.Scalar.toBits, h]
      exact ((Cde.Scalar.int i).ofBits_toBits x).symm.trans
        ((congrArg (Cde.Scalar.int i).ofBits bits).trans ((Cde.Scalar.int i).ofBits_toBits y))
    apply Bool.eq_iff_iff.mpr
    rw [cmpNum, decide_eq_true_eq, inj]
    cases i <;> exact beq_iff_eq.symm
  rw [eq] at h
  exact h

end LeanGen.VerifiedCCde.Preservation
