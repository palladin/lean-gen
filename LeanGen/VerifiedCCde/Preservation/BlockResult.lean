import LeanGen.VerifiedCCde.Preservation.Material

/-! Move the value of the selected branch to its enclosing variable.
The write commutes with releasing all the branch-local blocks. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open VerifiedCC.Spike (AByte)

variable {α : Type} {w : World} {s t u : Context} {P : Assertion} {V : ValueRel α}
    {Q : List Nat → Assertion} {base b n : Nat} {f : Store} {bs : List AByte}
    {ids : List Nat} {v : LocalVar} {e : Expr} {x : Except Semantics.Fault α}

theorem Store.release_replace (outside : b ∉ ids) :
    (f.replace b bs).release ids = (f.release ids).replace b bs := by
  suffices ∀ m : Mem, (writeBytes m b 0 bs).freeAll ids = writeBytes (m.freeAll ids) b 0 bs by
    simp [Store.replace,Store.release,this]
  induction ids with
  | nil => exact fun m => rfl
  | cons i ids ih =>
    simp only [List.mem_cons,not_or] at outside
    intro m
    rw [Mem.freeAll,Mem.freeAll,write_other (Ne.symm outside.1)]
    cases h : m.blocks i with
    | none => exact ih outside.2 m
    | some blk =>
      have eq : (writeBytes m b 0 bs).free i blk = writeBytes (m.free i blk) b 0 bs := by
        have atB : (m.free i blk).blocks b = m.blocks b := by simp [Mem.free, Mem.update, outside.1]
        unfold writeBytes
        rw [atB]
        cases m.blocks b with
        | none => rfl
        | some d =>
          simp only [Mem.free, Mem.update, Mem.mk.injEq]
          simp
          funext j
          by_cases h : j = b
          · simp [h,outside.1]
          · simp [h]
      exact (congrArg (fun mem => mem.freeAll ids) eq).trans (ih outside.2 (m.free i blk))

def resultBlock (dst a : Expr) (b : Block) :=
  Stmt.block b.names (b.statements.push (assign dst a))

theorem CaptureFrame.result {cont : Cont} {stk : List Frame}
    (cap : CaptureFrame w base P s t v Q)
    (value : ∀ ids, Evaluation w base (Q ids) (inner s) t x (fun f => V f e))
    (le : n ≤ s.locals.size) (old : PriorName u.locals.size v.name)
    (slot : Reserved w base n P v) (ty : v.type = e.ty) (copy : Material w V) (pre : P f) :
    Runs w x (fun a c => ∃ g, c = g.atStmt .null cont stk ∧ P g ∧ Keeps base n f g ∧
        Durable base u (fun d => V d (read (varExpr v))) g a)
      (f.atStmt (resultBlock (varExpr v) e t.block) cont stk) := by
  obtain ⟨act,mem,ids,alloc,start,inv⟩ := cap.enter f pre
  apply Runs.of_exec
  refine exec_block alloc (.done ?_)
  obtain ⟨_,code,app,exec⟩ := value ids
  have eq : t.block.statements.toList = code := by
    simpa [Appends,inner] using app
  rw [Array.toList_push,eq]
  refine (exec _ inv _ _ _).after ?_
  rintro a _ ⟨g,rfl,h,keep,val⟩
  obtain ⟨z,c,al,bytes,dtype,enc,result,lift⟩ := copy _ _ _ val.now
  rw [← ty] at dtype
  obtain ⟨id,cell,_,_⟩ := slot.ready g (cap.parent _ _ h)
  obtain ⟨post,finish,sep⟩ := cap.leave _ _ h
  obtain ⟨id',outer,fresh,write⟩ := slot.ready _ post
  have same : id = id' := Option.some.inj (cell.bound.symm.trans outer.bound)
  subst id'
  change Runs w (.ok a) (fun y c => ∃ g, c = g.atStmt .null cont stk ∧ P g ∧ Keeps base n f g ∧
    Durable base u (fun d => V d (read (varExpr v))) g y) _
  apply Runs.of_exec
  refine exec_nullSeq (.done (cell.store dtype enc result ?_))
  apply Runs.of_exec
  refine exec_nullSeqEnd (exec_nullEnd (.done ?_))
  have eq' := Store.release_replace (f := g) (bs := bytes) (sep id cell.bound)
  rw [show (g.replace id bytes).mem.freeAll ids = ((g.release ids).replace id bytes).mem
    from congrArg Store.mem eq']
  let done := (g.release ids).replace id bytes
  apply Runs.ok
  refine ⟨done,rfl,write bytes (.inr ⟨c,al,z,dtype,enc⟩),
    (((start.trans keep).trans finish).restrict le).trans (Keeps.replace fresh),?_⟩
  intro d future
  exact lift d _ ty (.read _) (outer.value dtype enc old future)

end LeanGen.VerifiedCCde.Preservation
