import LeanGen.VerifiedCCde.Preservation.StoreValue

/-! Specialize general C assignment to a scalar cell at offset zero. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

variable {w : World} {f : Store} {v : LocalVar} {b n al : Nat} {e : Expr}

theorem Slot.readable (h : Slot w f v b n al) :
    Readable ⟨w.program, f.act⟩ (varExpr v) (.int n false) al := by
  obtain ⟨i, ty, _⟩ := intTy_ty h.kind
  exact ⟨.inl ⟨i,ty⟩, h.plain, namedObj_var h.nonvolatile, h.access⟩

theorem Slot.writable (h : Slot w f v b n al) : Writable f.mem b 0 (.int n false) al := by
  obtain ⟨_, block, valid⟩ := h.cell
  exact ⟨_, block, by simpa [Chunk.size] using valid, Nat.dvd_zero _, trivial⟩

theorem Slot.storeComputed {α : Type} {out : Except Semantics.Fault α}
    {post : α → Config → Prop} {k : Cont} {stk : List Frame} {x : Nat}
    (h : Slot w f v b n al) (he : Computes w f e x) (fits : x < 2 ^ (8*n))
    (after : Runs w out post ((f.write b n x).atStmt .null k stk)) :
    Runs w out post (f.atStmt (VerifiedCCde.assign (varExpr v) e) k stk) := by
  apply Runs.of_exec
  refine h.readable.assign h.writable (.integer fits) ?_ (.named v) he ?_
  · exact (Settles.localVar (X := ⟨w.program, f.act⟩) (v := v) h.bound).mono
      (by rintro _ rfl; exact ⟨_,rfl⟩)
  · have eq : writeBytes f.mem b 0 ((bytesOfInt n x).map VerifiedCC.Spike.AByte.int) =
        storeMem f.mem b n x := by unfold writeBytes storeMem; cases f.mem.blocks b <;> rfl
    rw [eq]
    exact .done after

end LeanGen.VerifiedCCde.Preservation
