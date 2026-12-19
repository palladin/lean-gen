import LeanGen.VerifiedCCde.Preservation.Bound

/-! The C declaration for letL captures one evaluation of its operand. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Cde (Region Ty Dim ByValue)
open CdeTop.Operations (Derives)
variable {env : Dim.Env} {R : Relation env} {ρ : Region} {t u : Ty}

theorem Statement.letL [plain : ByValue t] {a b}
    {f : (Source env).Exp ρ t → (Source env).Stm ρ u} {g : Exp ρ t → Stm ρ u}
    (arg : Derives R (.exp ρ t) a b)
    (body : ∀ {x y}, Derives (R.bind x y) (.stm ρ u) (f x) (g y))
    (ih : ∀ {x y}, Statement (R.bind x y) (f x) (g y)) :
    Statement R ((Source env).letL a f) (backend.letL b g) := by
  intro M Γ s last names P dom code space res
  change (do let y ← snapshot (← b.run); (g ⟨pure y⟩).run : Build Unit) s = _ at code
  obtain ⟨e,d,first,tail⟩ := bind_ok code
  obtain ⟨y,o,make,next⟩ := bind_ok tail
  obtain ⟨n,align,rfl,rfl⟩ := snapshot_ok make
  let v := localVar d e.ty n false
  let j := initialized d v e
  have before : Growth s d := static arg dom.fixed first
  have init : Growth d j := Growth.declare rfl _
  have after : Growth j last :=
    static body (dom.fixed.bind (fun _ => .error .outOfBounds) (read (varExpr v))) next
  have area := (space.right before).left after
  obtain ⟨mem,decl,prior⟩ := area.fresh rfl
  have here := dom.advance before
  intro st start pre tail k stk
  have val := dom.expression arg first ((space.left after).left init) st
  rw [(val.appended.trans ((Appends.init d v #[.store #[] e]).trans after.appended)).emitted,
    List.append_assoc,List.append_assoc,List.singleton_append]
  refine val.thenRun (g := fun x => f (fun _ => .ok x) st) pre ?_
  intro x h _ entry _ value
  obtain ⟨z,c,al,bytes,img,data,enc,ev⟩ := image_of_value M.lp plain value
  obtain ⟨id,active⟩ := here.workspace.slots h entry.1 _ mem
  have slot := active.auto M.lp (PlainLocal.of_alignment img.basic align)
    ((here.workspace.working h entry.1).declared decl)
  have fresh := here.fresh entry.1 (v := v) rfl active.1 slot.bound
  let J := fun h => P h ∧ Saved v id c al z h
  have saved : Domain M Γ ρ R j names J := here.snapshot rfl active.1 prior
  have bind := saved.bind (r := ρ) (t := t) x (read (varExpr v)) (by
    intro store ph dest keep
    have dcl := (saved.workspace.working store ph).declared decl
    have dcl' : dest.act.localVar v.name = some v := by
      unfold Act.localVar; rw [keep.body]; exact dcl
    exact (ph.2.keep (M := M) (s := j) prior keep).read (M := M) dcl' img data)
  have post : HoldsState env M Γ ρ J st (h.replace id bytes) :=
    ⟨⟨here.change entry.1 active.1 fresh bytes,slot.bound,(slot.cell data).written enc⟩,
      here.keep entry (Keeps.replace fresh)⟩
  apply Runs.of_exec
  refine exec_nullSeq (.done (slot.initialise data enc ev ?_))
  exact (ih bind next ((space.right before).right init) res st _ post tail k stk).mono
    fun _ _ result => completion.weaken (env := env) (ρ := ρ) res
      (fun _ _ h => ⟨h.1.1,h.2⟩) result

end LeanGen.VerifiedCCde.Preservation
