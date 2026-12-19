import LeanGen.VerifiedCCde.Preservation.ArrayRead
import LeanGen.VerifiedCCde.Preservation.Locals

/-! A mutable buffer is disjoint from the two parameter cells used to
access it. Assigning an element changes the array in place and leaves the
original length and pointer available for the next iteration. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open VerifiedCC.Spike (AByte)

def Store.setElement (f : Store) (b : Nat) (k : Cde.Scalar) (i value : Nat) : Store :=
  { f with mem := writeBytes f.mem b (i * bytes k) ((bytesOfInt (bytes k) value).map AByte.int) }

structure Mutable (f : Store) (i : Nat) (k : Cde.Scalar) (xs : Array k.denote) (data : Nat) : Prop where
  input : ArrayInput f i k xs data
  separateLen : f.act.locals (scalarAt i .u64).name ≠ some data
  separatePtr : f.act.locals (arrayVar (i+1) k).name ≠ some data

variable {w : World} {f : Store} {k : Cde.Scalar} {xs : Array k.denote}
    {x : k.denote} {i data j z : Nat} {a idx e : Expr}

theorem scalarDeref_ok (ta : a.ty = ptr (scalar k)) (idx : Expr) :
    deref (indexed a idx k) = .ok (elementLval a idx k) := by
  unfold elementLval indexed
  rw [ta]
  rfl

theorem Mutable.update (h : Mutable f i k xs data) (lt : j < xs.size) (rep : Represents k x z) :
    Mutable (f.setElement data k j z) i k (xs.set j x lt) data := by
  obtain ⟨⟨fit, len, ptr, buf⟩, sepLen, sepPtr⟩ := h
  refine ⟨⟨by simpa using fit, ?_, ?_, buf.updated j lt rep⟩, sepLen, sepPtr⟩
  · rw [Array.size_set]
    obtain ⟨b, name, decl, read⟩ := len
    have ne : b ≠ data := by rintro rfl; exact sepLen name
    refine ⟨b,name,decl,?_⟩
    simp only [Store.setElement, cellVal, write_other ne]
    exact read
  · obtain ⟨b, blk, name, decl, block, rest⟩ := ptr
    have ne : b ≠ data := by rintro rfl; exact sepPtr name
    exact ⟨b,blk,name,decl,(write_other ne).trans block,rest⟩

theorem Buffer.assign {α : Type} {out : Except Semantics.Fault α}
    {post : α → Config → Prop} {cont : Cont} {stk : List Frame}
    (lp : LP64 w) (buf : Buffer f.mem data k xs)
    (pointer : PointerValue w f a k data 0) (index : SizeValue w f idx j) (lt : j < xs.size)
    (rep : Represents k x z) (value : Computes w f e z)
    (after : Runs w out post ((f.setElement data k j z).atStmt .null cont stk)) :
    Runs w out post (f.atStmt (VerifiedCCde.assign (elementLval a idx k) e) cont stk) := by
  obtain ⟨_,_,cell⟩ := buf.atIndex j lt
  have within := cell.within
  have ptr := Settles.ptrAdd (ty := a.ty) pointer.val index.val
    (sz := bytes k) (by rw [Nat.zero_add]; exact within)
  rw [Nat.zero_add] at ptr
  have place := Settles.deref (scalar k) ptr
  have fit : z < 2 ^ (8 * bytes k) := by rw [bytes_width]; exact rep.1
  apply Runs.of_exec
  exact (pointer.access (idx := idx) lp).assign cell.writable (.integer fit)
    place (.pointer ..) value (.done after)

theorem Mutable.assign {α : Type} {out : Except Semantics.Fault α}
    {post : α → Config → Prop} {cont : Cont} {stk : List Frame}
    (lp : LP64 w) (h : Mutable f i k xs data)
    (index : SizeValue w f idx j) (lt : j < xs.size)
    (value : ScalarValue w f e k x)
    (after : ∀ g, Mutable g i k (xs.set j x lt) data → Runs w out post (g.atStmt .null cont stk)) :
    Runs w out post (f.atStmt
      (VerifiedCCde.assign (elementLval (read (varExpr (arrayVar (i+1) k))) idx k) e) cont stk) := by
  obtain ⟨z, rep, val⟩ := value.raw
  exact h.input.2.2.2.assign lp (h.input.2.2.1.value lp) index lt rep val
    (after _ (h.update lt rep))

end LeanGen.VerifiedCCde.Preservation
