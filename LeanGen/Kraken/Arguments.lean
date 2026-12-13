import LeanGen.Kraken.Packed

/-! Procedure inputs in argument order. The target supplies the function mapping
an argument word index to its register value. Arrays take a length and a pointer. -/

set_option autoImplicit false

namespace LeanGen.Native
open CdeTop (Param ProcArgs)
open Std.ExtHashMap

/-- Scalar values consume one argument word, buffers consume two. -/
inductive Actual where
  | scalar (k : Cde.Scalar) (x : k.denote)
  | array (k : Cde.Scalar) (xs : Array k.denote)

def actuals : (ps : List Param) → ProcArgs ps → List Actual
  | [], _ => []
  | .base k :: ps, xs =>
    let pair := ProcArgs.uncons (.base k) ps xs
    .scalar k pair.1 :: actuals ps pair.2
  | .array k :: ps, xs =>
    let pair := ProcArgs.uncons (.array k) ps xs
    .array k pair.1 :: actuals ps pair.2

/-- Array lengths populate the dimension environment in parameter order. -/
abbrev dimensions (ps : List Param) (xs : ProcArgs ps) : Cde.Dim.Env :=
  fun i => (ProcArgs.sizes ps xs)[i]?.getD 0

/-- Later parameters preserve the dimension slots already assigned. -/
theorem sizes_preserved {i n : Nat} (ps : List Param) (xs : ProcArgs ps)
    (initial : Array Nat) (h : initial[i]? = some n) :
    (ProcArgs.sizes ps xs initial)[i]? = some n := by
  induction ps generalizing initial with
  | nil => exact h
  | cons p ps ih =>
    rw [ProcArgs.sizes, ProcArgs.foldl_cons]
    apply ih
    cases p with
    | base => exact h
    | array =>
      obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp h
      exact Array.getElem?_push_lt hi

/-- The caller owns a disjoint allocation for each read-only buffer. -/
def caller (reg : Nat → UInt64) (rest : DataMem) : Nat → List Actual → DataMem → Prop
  | _, [] => Eq rest
  | i, .scalar _ _ :: as => caller reg rest (i + 1) as
  | i, .array k xs :: as =>
    Eq ((packed k xs).At (reg (i + 1)).toBitVec) ⋆ caller reg rest (i + 2) as

/-- Scalar arguments are zero-extended bit patterns, including signed
scalars. Buffers must fit the 64-bit address space. -/
def Passed (reg : Nat → UInt64) : Nat → List Actual → Prop
  | _, [] => True
  | i, .scalar k x :: as => reg i = (k.toBits x).toUInt64 ∧ Passed reg (i + 1) as
  | i, .array k xs :: as => reg i = xs.size.toUInt64 ∧ xs.size < 2 ^ 64 ∧
    xs.size * (k.width / 8) ≤ 2 ^ 64 ∧ Passed reg (i + 2) as

/-- What the callee needs. Each buffer is readable, even when two parameters alias. -/
def Conforms (reg : Nat → UInt64) (P : DataMem → Prop) : Nat → List Actual → Prop
  | _, [] => True
  | i, .scalar k x :: as =>
    (Admissible (.scalar k) (reg i) ∧ Runtime.decode k (reg i) = x) ∧ Conforms reg P (i + 1) as
  | i, .array k xs :: as =>
    (reg i).toNat = xs.size ∧ Readable P k xs (reg (i + 1)) ∧ Conforms reg P (i + 2) as

theorem Conforms.frame {P Q : DataMem → Prop} {reg : Nat → UInt64} {i : Nat} {args : List Actual}
    (h : Conforms reg P i args) : Conforms reg (Q ⋆ P) i args := by
  induction args generalizing i with
  | nil => trivial
  | cons a xs ih =>
    cases a with
    | scalar => exact ⟨h.1, ih h.2⟩
    | array => exact ⟨h.1, h.2.1.frame, ih h.2.2⟩

theorem Passed.conforms {reg : Nat → UInt64} {rest : DataMem} {i : Nat} {args : List Actual}
    (h : Passed reg i args) : Conforms reg (caller reg rest i args) i args := by
  induction args generalizing i with
  | nil => trivial
  | cons a xs ih =>
    cases a with
    | scalar k x =>
      refine ⟨?_, ih h.2⟩
      rw [h.1]
      exact scalar_word x
    | array k ys =>
      obtain ⟨len, sz, le, tail⟩ := h
      refine ⟨by rw [len, Nat.toUInt64, UInt64.toNat_ofNat_of_lt' sz], ?_, (ih tail).frame⟩
      rw [caller, sep_comm]
      exact (readable_packed _ le).frame

end LeanGen.Native
