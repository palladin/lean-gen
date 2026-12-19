import LeanGen.VerifiedCCde.Preservation.Packet

/-! One step of VerifiedCC's parameter binder, including the entry conversion and the unique initialization of the fresh block. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

namespace Argument
variable {w : World} {f : Store} {a : Argument} {i base : Nat}

theorem layout (lp : LP64 w) (a : Argument) (cs : Array Composite) :
    0 < a.size ∧ a.size + a.size ≤ Mem.addrBound ∧ a.chunk.size = a.size ∧
    VerifiedCC.C.sizeOf w.program.target a.type.ty = some a.size ∧
    accessOf w.program.target a.type = some (a.chunk,a.size) ∧
    volRanges w.program.target cs a.size a.type = [] ∧ localKind a.type = .object true ∧
    (∀ fk, a.type.ty.nonAtomic ≠ .float fk) ∧ (∀ c, a.type.ty ≠ .composite c) := by
  rw [show w.program.target = .x86_64_linux from lp]
  cases a <;> try (rename_i k _ _; cases k <;> try (rename_i j _; cases j))
  all_goals
    refine ⟨?_,?_,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
    · apply of_decide_eq_true; rfl
    · apply of_decide_eq_true; rfl
    · intro _ eq; cases eq
    · intro _ eq; cases eq

theorem entry (lp : LP64 w) (a : Argument) :
    entryVal w.program.target a.type.ty a.type.ty a.value = a.value := by
  rw [show w.program.target = .x86_64_linux from lp]
  cases a with
  | address => rfl
  | num k z fit =>
    have cv : entryVal .x86_64_linux (scalar k).ty (scalar k).ty (.int z) =
        .int (wrapU k.width z) := by
      cases k with
      | int j => cases j <;> rfl
      | _ => rfl
    have eq : wrapU k.width z = z := Int.emod_eq_of_lt (by omega) (by exact_mod_cast fit)
    rw [eq] at cv
    exact cv

def reserve (f : Store) (i : Nat) (a : Argument) :=
  f.allocate (a.formalAt i).var a.size a.size

def place (f : Store) (i : Nat) (a : Argument) :=
  (reserve f i a).replace f.mem.next a.encoded

theorem reserved (lp : LP64 w) (act : Activation base f) (i : Nat) (a : Argument) :
    Activation base (reserve f i a) ∧
      Writable (reserve f i a).mem f.mem.next 0 a.chunk a.size := by
  obtain ⟨pos,fit,width,_⟩ := layout lp a #[]
  obtain ⟨blk,hb,ok⟩ : CellAt (reserve f i a).mem f.mem.next a.size a.size :=
    cellAt_alloc pos (Nat.le_refl _) (Nat.dvd_refl _) pos
  exact ⟨act.alloc _ pos fit,blk,hb,by simpa [width] using ok,Nat.dvd_zero _,trivial⟩

theorem places (lp : LP64 w) (act : Activation base f) (i : Nat) (a : Argument) :
    Activation base (place f i a) ∧ Encoded (place f i a).mem f.mem.next 0 a.chunk a.size a.value := by
  obtain ⟨ready,cell⟩ := reserved lp act i a
  exact ⟨ready.replace _ _,cell.written a.enc⟩

theorem earlier {b : Nat} (lt : b < f.mem.next) :
    (place f i a).mem.blocks b = f.mem.blocks b :=
  (write_other (Nat.ne_of_lt lt)).trans (alloc_blocks_ne (Nat.ne_of_lt lt))

theorem next : (place f i a).mem.next = f.mem.next + 1 := by
  unfold place Store.replace
  rw [writeBytes_next]
  rfl

theorem bind_iff (lp : LP64 w) (act : Activation base f) {as : List Argument}
    {d : Act} {m : Mem} {ids : List Nat} :
    BindParams w.program f.act f.mem (params i (a :: as)) ((a :: as).map value) d m ids ↔
      ∃ tail, ids = f.mem.next :: tail ∧ BindParams w.program (place f i a).act
        (place f i a).mem (params (i+1) as) (as.map value) d m tail := by
  obtain ⟨_,_,_,sz,access,vol,kind,notFloat,notAgg⟩ := layout lp a (w.program.comps f.act.unit)
  obtain ⟨ready,cell⟩ := reserved lp act i a
  simp only [params,List.map_cons]
  have conv := entry lp a
  constructor
  · intro step
    generalize hv : a.value = z at step
    cases step with
    | cons size ac _ init rest =>
      subst z
      change VerifiedCC.C.sizeOf _ a.type.ty = _ at size
      change accessOf _ a.type = _ at ac
      rw [sz] at size
      rw [access] at ac
      cases size
      cases ac
      simp only [formalAt,parameterAt,vol,kind,conv] at init rest ⊢
      obtain ⟨_,_,rfl⟩ := a.enc.init_inv init
      exact ⟨_,rfl,rest⟩
    | consFlt _ _ _ incoming => exact (notFloat _ incoming).elim
    | consAgg agg => exact (notAgg _ agg).elim
  · rintro ⟨tail,rfl,rest⟩
    refine BindParams.cons (m₂ := (place f i a).mem) sz access ?_ ?_ ?_
    all_goals simp only [formalAt,parameterAt,vol,kind,conv]
    · exact ready.memory.consistent
    · exact cell.init a.enc
    · exact rest
end Argument

end LeanGen.VerifiedCCde.Preservation
