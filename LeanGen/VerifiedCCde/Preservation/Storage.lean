import LeanGen.VerifiedCCde.Preservation.Aggregate

/-! Local storage initialized by a Cde initializer tree. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Cde (Region Ty Dim Live)
open CdeTop.Operations (Derives)
open Storage
variable {env : Dim.Env} {R : Relation env} {ρ : Region} {t u : Ty}

theorem storage_ok {b : TargetInit ρ t} {s o : Context} {y : Expr}
    (built : storage b s = .ok (y,o)) :
    ∃ obj d n, object b s = .ok (obj,d) ∧ alignment obj.ty d = .ok (n,d) ∧
      let v := localVar d obj.ty n true
      y = objectAddress (varExpr v) ∧ o = declared d v (steps 0 obj.stores).toArray := by
  unfold storage at built
  obtain ⟨j,_,first,more⟩ := bind_ok built
  obtain ⟨obj,d,last,more⟩ := bind_ok more
  obtain ⟨e,_,make,eq⟩ := bind_ok more
  obtain ⟨n,align,rfl,rfl⟩ := declare_ok make
  cases eq
  refine ⟨obj,d,n,?_,align,rfl,rfl⟩
  change (initializers b s >>= fun x => x.1.finish x.2) = _
  rw [first]; exact last

theorem Statement.newStorage [Cde.IsBase t] [live : Live ρ t] [Live ρ u] {a b}
    {f : (Source env).Exp (.local t ρ) (FreshPtr ρ t) → (Source env).Stm (.local t ρ) u}
    {g : Exp (.local t ρ) (FreshPtr ρ t) → Stm (.local t ρ) u}
    (arg : Derives R (.init ρ t) a b)
    (body : ∀ {x y}, Derives (R.bind x y) (.stm (.local t ρ) u) (f x) (g y))
    (start : Initial R a b)
    (ih : ∀ {x y}, Statement (R.bind x y) (f x) (g y)) :
    Statement R ((Source env).newStorage a f) (backend.newStorage b g) := by
  intro M Γ s last names P dom code space res
  change (do let p ← storage b; (g ⟨pure p⟩).run : Build Unit) s = _ at code
  obtain ⟨y,o,make,next⟩ := bind_ok code
  obtain ⟨obj,d,n,first,align,rfl,rfl⟩ := storage_ok make
  let v := localVar d obj.ty n true
  let ops := (steps 0 obj.stores).toArray
  let j := declared d v ops
  have before := object_shape arg dom.fixed first
  have init : Growth d j := Growth.declare rfl _
  have after : Growth j last :=
    static body (dom.fixed.bind (current env ρ t) (objectAddress (varExpr v))) next
  have area := (space.right before).left after
  obtain ⟨mem,decl,_⟩ := area.fresh rfl
  have here := dom.advance before
  intro st store pre tail k stk
  have val := start.finish dom first ((space.left after).left init) (Nat.le_refl _) st
  rw [(val.appended.trans ((Appends.init d v ops).trans after.appended)).emitted,
    List.append_assoc,List.append_assoc,List.singleton_append]
  refine val.thenRun (g := fun x => f (current env ρ t) (x,st) >>= fun y =>
    .ok (outerResult env ρ t u y)) pre ?_
  intro x h _ entry _ value
  obtain ⟨id,active⟩ := here.workspace.slots h entry.1 _ mem
  have work := here.workspace.working h entry.1
  have slot := active.resident (work.declared decl)
  have fresh := here.fresh entry.1 (v := v) rfl active.1 slot.bound
  apply Runs.of_exec
  refine exec_nullSeq (.done (value.initialise slot align (by rw [← dom.unit]; exact area.layouts)
    (by rw [work.future.unit]; exact dom.unit) dom.unit work.act fresh ?_))
  intro dest wrote leaf size cell addr
  have bound : dest.act.locals v.name = some id := by rw [wrote.act]; exact slot.bound
  exact Statement.inScope (p := ⟨id,0,leaf⟩) (u := u) here live area rfl
    (wrote.post here active.1 fresh entry) active.1 bound cell addr ih next
    ((space.right before).right init) res tail k stk

end LeanGen.VerifiedCCde.Preservation
