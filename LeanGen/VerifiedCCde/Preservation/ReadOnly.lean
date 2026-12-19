import LeanGen.VerifiedCCde.Preservation.BufferState
import LeanGen.VerifiedCCde.Preservation.WritableEntry

/-! A result buffer must be separate from the input blocks and parameter
cells. The read-only inputs are allowed to alias each other. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open VerifiedCC.Spike (AByte)
open Native (Actual)

/-- C position after binding the read-only formal parameters. -/
def afterInputs : Nat → List Actual → Nat
  | i, [] => i
  | i, .scalar .. :: rest => afterInputs (i+1) rest
  | i, .array .. :: rest => afterInputs (i+2) rest

def ReadOnly (base data : Nat) (f : Store) : Nat → List Actual → Prop
  | _, [] => True
  | i, .scalar k x :: rest =>
    Input f i k x ∧ f.act.locals (scalarAt i k).name ≠ some data ∧
    ReadOnly base data f (i+1) rest
  | i, .array k xs :: rest =>
    (∃ b, b < base ∧ b ≠ data ∧ ArrayInput f i k xs b) ∧
    f.act.locals (scalarAt i .u64).name ≠ some data ∧
    f.act.locals (arrayVar (i+1) k).name ≠ some data ∧ ReadOnly base data f (i+2) rest

variable {base cut data i : Nat} {f g : Store} {args : List Actual} {env : Cde.Dim.Env}
    {R S : Relation env} {s t : Context}

theorem Formals.after (h : Formals env R s args S t) :
    t.params.size = afterInputs s.params.size args := by
  induction h with
  | nil => rfl
  | scalar _ ih => simpa only [pushParam,afterInputs,Array.size_push] using ih
  | array _ _ ih => simpa only [pushArray,pushParam,afterInputs,Array.size_push] using ih

theorem ReadOnly.supplied (h : ReadOnly base data f i args) : Supplied base f i args := by
  induction args generalizing i with
  | nil => trivial
  | cons a rest ih =>
    cases a with
    | scalar => exact ⟨h.1,ih h.2.2⟩
    | array =>
      obtain ⟨b,lt,_,arg⟩ := h.1
      exact ⟨⟨b,lt,arg⟩,ih h.2.2.2⟩

theorem ReadOnly.keep (h : ReadOnly base data f i args) (keep : Keeps base cut f g) :
    ReadOnly base data g i args := by
  induction args generalizing i with
  | nil => trivial
  | cons a rest ih =>
    cases a with
    | scalar k =>
      refine ⟨keep.input h.1,?_,ih h.2.2⟩
      rw [keep.names (scalarAt i k).name (.inl ⟨i,rfl⟩)]
      exact h.2.1
    | array k =>
      obtain ⟨b,lt,ne,arg⟩ := h.1
      refine ⟨⟨b,lt,ne,keep.array lt arg⟩,?_,?_,ih h.2.2.2⟩
      · rw [keep.names (scalarAt i .u64).name (.inl ⟨i,rfl⟩)]; exact h.2.1
      · rw [keep.names (arrayVar (i+1) k).name (.inl ⟨i+1,rfl⟩)]; exact h.2.2.1

theorem ReadOnly.write (h : ReadOnly base data f i args) (off : Nat) (bs : List AByte) :
    ReadOnly base data {f with mem := writeBytes f.mem data off bs} i args := by
  have preserve {j : Nat} {k : Cde.Scalar} {x : k.denote} (input : Input f j k x)
      (sep : f.act.locals (scalarAt j k).name ≠ some data) :
      Input {f with mem := writeBytes f.mem data off bs} j k x := by
    obtain ⟨b,loc,decl,val⟩ := input
    have ne : b ≠ data := by rintro rfl; exact sep loc
    refine ⟨b,loc,decl,?_⟩
    simp only [cellVal,write_other ne]
    exact val
  induction args generalizing i with
  | nil => trivial
  | cons a rest ih =>
    cases a with
    | scalar => exact ⟨preserve h.1 h.2.1,h.2.1,ih h.2.2⟩
    | array k =>
      obtain ⟨b,lt,ne,fit,len,addr,small,blk,get,cells⟩ := h.1
      refine ⟨⟨b,lt,ne,fit,preserve len h.2.1,?_,small,blk,(write_other ne).trans get,cells⟩,
        h.2.1,h.2.2.1,ih h.2.2.2⟩
      obtain ⟨d,obj,loc,decl,ptr,ok⟩ := addr
      have diff : d ≠ data := by rintro rfl; exact h.2.2.1 loc
      exact ⟨d,obj,loc,decl,(write_other diff).trans ptr,ok⟩

end LeanGen.VerifiedCCde.Preservation
