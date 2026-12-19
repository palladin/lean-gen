import LeanGen.VerifiedCCde.Preservation.ObjectAddress

/-! Enter a C declaration with explicit initializer steps. VerifiedCC zeroes aggregate padding before member stores. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Cde (Ty Dim)
open Storage
variable {w : World} {f : Store} {v : LocalVar} {b : Nat} {xs : List InitStep}
    {α : Type} {out : Except Semantics.Fault α} {post : α → Config → Prop}
    {k : Cont} {stk : List Frame}

theorem Resident.beginInit (slot : Resident w f v b) (ne : xs ≠ [])
    (next : ∀ g, Wrote b 0 f g → Runs w out post (g.atStmt .null (.initRest b v.type xs k) stk)) :
    Runs w out post (f.atStmt (.init v.name xs.toArray) k stk) := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    apply Runs.of_exec
    by_cases ordinary : holdsComp v.type.ty = false ∨ wholeInit (x :: xs).toArray = true
    · refine Exec.det (.initS slot.bound slot.declared ordinary) ?_ ?_
      · intro _ _ step
        cases step with
        | initS bound decl =>
          rw [slot.bound] at bound
          rw [slot.declared] at decl
          cases bound; cases decl; exact ⟨rfl,rfl⟩
        | initAgg _ decl agg many =>
          rw [slot.declared] at decl
          cases decl
          simp [agg,many] at ordinary
      · rw [List.toList_toArray]
        exact .done (next f .start)
    · simp only [not_or,Bool.not_eq_false,Bool.not_eq_true] at ordinary
      obtain ⟨agg,many⟩ := ordinary
      obtain ⟨n,size,blk,get,ok⟩ := slot.bytes
      refine Exec.det (.initAgg slot.bound slot.declared agg many size get ok.2.1 ok.2.2.2.1) ?_ ?_
      · intro _ _ step
        cases step with
        | initS _ decl cond =>
          rw [slot.declared] at decl
          cases decl
          simp [agg,many] at cond
        | initAgg bound decl _ _ sz found =>
          rw [slot.bound] at bound; cases bound
          rw [slot.declared] at decl; cases decl
          rw [size] at sz; cases sz
          rw [get] at found; cases found
          exact ⟨rfl,rfl⟩
      · rw [List.toList_toArray]
        have run := next _ (Wrote.start.write (Nat.le_refl _) (List.replicate n (.int 0)))
        simp only [writeBytes,get] at run
        exact .done run

variable {env : Dim.Env} {M : Session} {Γ : Atlas} {cut : Nat} {s : Context}
    {t : Ty} {x : t.denoteIn env} {obj : ObjectInit} {al : Nat}

theorem Prepared.initialise (data : Prepared (env := env) M Γ cut f t x obj)
    (slot : Resident M.world f (localVar s obj.ty al true) b)
    (align : alignment obj.ty s = .ok (al,s)) (layout : List.IsPrefix s.composites.toList Γ.layouts.toList)
    (unit : M.world.program.comps f.act.unit = Γ.layouts)
    (link : M.layouts = Γ.layouts) (act : Activation M.base f)
    (fresh : ¬Protected M.base cut f b)
    (next : ∀ g, Wrote b 0 f g → ∀ leaf sz,
      Contents env Γ M.world g.mem t x ⟨b,0,leaf⟩ sz →
      LocalAddress M (localVar s obj.ty al true) ⟨b,0,leaf⟩
        (objectAddress (varExpr (localVar s obj.ty al true))) →
      Runs M.world out post (g.atStmt .null k stk)) :
    Runs M.world out post (f.atStmt (.init (localVar s obj.ty al true).name
      (steps 0 obj.stores).toArray) k stk) := by
  obtain ⟨ne,d,shape,fill⟩ := data
  have eq := shape.alignment layout align
  let v := localVar s obj.ty al true
  have area := shape.space (M := M) (v := v) slot unit eq
  have small := Space.small area act
  apply slot.beginInit
  · cases h : obj.stores with
    | nil => contradiction
    | cons hd => cases hd; simp [steps]
  intro g wrote
  have writes := fill (wrote.keeps fresh) (wrote.fresh fresh) (by rw [wrote.act]; exact unit)
    (wrote.space area) small PathMap.ident
  have idEq : embed (fun p => p) obj.stores = obj.stores := by simp [embed]
  rw [idEq] at writes
  have work := writes (out := out) (post := post) 0 [] k stk fun h more value =>
    initNil (next h (wrote.trans more (Nat.le_refl _)) d.leaf d.size value
      (shape.address (v := v) link eq))
  rw [List.append_nil] at work
  exact work

end LeanGen.VerifiedCCde.Preservation
