import LeanGen.VerifiedCCde.Preservation.LocalScope

/-! Local initialisation and mutable references, including references to references. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Cde (Region Ty Dim ByValue Live)
open CdeTop.Operations (Derives)
variable {env : Dim.Env} {R : Relation env} {ρ : Region} {t u : Ty}
    {M : Session} {v : LocalVar} {b : Nat}

theorem Resident.designates {w : World} {f : Store} (slot : Resident w f v b)
    (plain : v.type.quals.volatile = false) : Designates w f (varExpr v) ⟨b,0,v.type⟩ :=
  ⟨rfl,rfl,.named v,(PlainName.localVar slot.declared plain).named,
    (Settles.localVar (X := ⟨w.program,f.act⟩) (v := v) slot.bound).mono
      (by rintro _ rfl; exact ⟨_,rfl⟩)⟩

theorem LocalAddress.variable (plain : v.type.quals.volatile = false) :
    LocalAddress M v ⟨b,0,v.type⟩ (address (varExpr v)) :=
  fun _ _ slot => (slot.designates plain).address (PlainName.localVar slot.declared plain) plain
    (by intros; simp [varExpr,lval,Expr.node])

abbrev FreshPtr (ρ : Region) (t : Ty) := Ty.ptr t (.local t ρ)

theorem Statement.newRef [plain : ByValue t] [live : Live ρ t] [Live ρ u] {a b}
    {f : (Source env).Exp (.local t ρ) (FreshPtr ρ t) → (Source env).Stm (.local t ρ) u}
    {g : Exp (.local t ρ) (FreshPtr ρ t) → Stm (.local t ρ) u}
    (arg : Derives R (.exp ρ t) a b)
    (body : ∀ {x y}, Derives (R.bind x y) (.stm (.local t ρ) u) (f x) (g y))
    (ih : ∀ {x y}, Statement (R.bind x y) (f x) (g y)) :
    Statement R ((Source env).newRef a f) (backend.newRef b g) := by
  intro M Γ s last names P dom code space res
  change (do
    let x ← b.run
    let v ← declare x.ty #[.store #[] x] true
    (g ⟨pure (address v)⟩).run : Build Unit) s = _ at code
  obtain ⟨e,d,first,tail⟩ := bind_ok code
  obtain ⟨y,o,make,next⟩ := bind_ok tail
  obtain ⟨n,align,rfl,rfl⟩ := declare_ok make
  let v := localVar d e.ty n true
  let j := initialized d v e
  have before : Growth s d := static arg dom.fixed first
  have init : Growth d j := Growth.declare rfl _
  have after : Growth j last :=
    static body (dom.fixed.bind (current env ρ t) (address (varExpr v))) next
  have area := (space.right before).left after
  obtain ⟨mem,decl,_⟩ := area.fresh rfl
  have here := dom.advance before
  intro st start pre tail k stk
  have val := dom.expression arg first ((space.left after).left init) st
  rw [(val.appended.trans ((Appends.init d v #[.store #[] e]).trans after.appended)).emitted,
    List.append_assoc,List.append_assoc,List.singleton_append]
  refine val.thenRun (g := fun x => f (current env ρ t) (x,st) >>= fun y =>
    .ok (outerResult env ρ t u y)) pre ?_
  intro x h _ entry _ value
  obtain ⟨z,c,al,bytes,img,data,enc,ev⟩ := image_of_value M.lp plain value
  obtain ⟨id,active⟩ := here.workspace.slots h entry.1 _ mem
  have slot := active.value M.lp (PlainLocal.of_alignment (t := d) img.basic align)
    ((here.workspace.working h entry.1).declared decl)
  have fresh := here.fresh entry.1 (v := v) rfl active.1 slot.bound
  have post : HoldsState env M Γ ρ P st (h.replace id bytes) :=
    ⟨here.change entry.1 active.1 fresh bytes,here.keep entry (Keeps.replace fresh)⟩
  have cell : Contents env Γ M.world (h.replace id bytes).mem t x ⟨id,0,v.type⟩ c.size :=
    .atom img data ((slot.cell data).written enc)
  apply Runs.of_exec
  refine exec_nullSeq (.done (slot.initialise data enc ev ?_))
  exact Statement.inScope (p := ⟨id,0,v.type⟩) (u := u) here live area rfl post active.1 slot.bound cell
    (LocalAddress.variable data.plain) ih next ((space.right before).right init) res tail k stk

end LeanGen.VerifiedCCde.Preservation
