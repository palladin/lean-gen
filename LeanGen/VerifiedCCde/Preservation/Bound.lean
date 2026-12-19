import LeanGen.VerifiedCCde.Preservation.InitValue

/-! Binding a value to a fresh C local preserves the earlier frame. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Cde (Region Ty Dim)
open VerifiedCC.Spike (AByte)

variable {env : Dim.Env} {M : Session} {Γ : Atlas} {ρ r : Region} {t : Ty}
    {R : Relation env} {s d u : Context} {names : List String} {P Q : Assertion}
    {v : LocalVar} {steps : Array InitStep} {f g : Store} {b : Nat}

theorem Domain.bind (h : Domain M Γ ρ R s names P) (x : t.denoteIn env) (e : Expr)
    (val : ∀ f, P f → Durable M.base s (fun g => MeaningOf env Γ M.world t g e) f x) :
    Domain M Γ ρ (R.bind (σ := r) (t := t) (fun _ => .ok x) ⟨pure e⟩) s names P :=
  ⟨h.sites,h.unit,h.workspace,h.linked,Bindings.bind h.bindings x e val,h.dims,h.roots,h.writes⟩

theorem Domain.enrich (h : Domain M Γ ρ R s names P) (J : Assertion)
    (keep : ∀ f g, P f → J f → Keeps M.base s.locals.size f g → J g)
    (write : ∀ f, P f → J f → ∀ {r p}, Γ.roots r = some p → ∀ off bs,
      J { f with mem := writeBytes f.mem p.b off bs }) :
    Domain M Γ ρ R s names (fun f => P f ∧ J f) := by
  refine ⟨h.sites,h.unit,?_,h.linked,?_,fun i e found f pre => h.dims i e found f pre.1,
    fun f pre => h.roots f pre.1,fun f pre _ _ hit off bs plain =>
      ⟨h.writes f pre.1 hit off bs plain,write f pre.1 pre.2 hit off bs⟩⟩
  · exact ⟨fun f pre => h.workspace.working f pre.1,fun f pre => h.workspace.slots f pre.1,
      fun f g pre work eq retain => ⟨h.workspace.frame f g pre.1 work eq retain,keep f g pre.1 pre.2 eq⟩⟩
  · intro _ _ _ _ bound
    obtain ⟨x,e,src,gen,val⟩ := h.bindings bound
    exact ⟨x,e,src,gen,fun f pre => val f pre.1⟩

theorem Span.fresh (space : Span M names s (declared s v steps)) (name : v.name = s!"v{s.locals.size}") :
    v.name ∈ names ∧ M.root.act.localVar v.name = some v ∧
    PriorName (declared s v steps).locals.size v.name := by
  have range : InRange s.locals.size (declared s v steps).locals.size v.name :=
    ⟨_,Nat.le_refl _,by simp [declared],name⟩
  exact ⟨(space.covers.active _ range).mpr (by simp [declared]),
    space.covers.table.local (by simp [declared]),range.prior⟩

theorem Domain.fresh (h : Domain M Γ ρ R s names P) (pre : P f)
    (name : v.name = s!"v{s.locals.size}") (lo : M.base ≤ b) (bound : f.act.locals v.name = some b) :
    ¬Protected M.base s.locals.size f b :=
  (h.workspace.working f pre).act.fresh lo (Nat.le_refl _) (name ▸ bound)

theorem Domain.change (h : Domain M Γ ρ R s names P) (pre : P f)
    (lo : M.base ≤ b) (fresh : ¬Protected M.base s.locals.size f b) (bs : List AByte) :
    P (f.replace b bs) :=
  h.workspace.frame _ _ pre ((h.workspace.working f pre).replace lo bs) (Keeps.replace fresh)
    (fun _ _ _ active => active.change ..)

theorem Image.basic {w : World} {x : t.denoteIn env} {ty z} (h : Image env Γ w t x ty z) :
    valueType ty = true := by
  cases h with
  | @scalar k => cases k with
    | int j => cases j <;> exact decide_eq_true rfl
    | _ => exact decide_eq_true rfl
  | pointer => exact decide_eq_true rfl
  | _ => exact decide_eq_true rfl

structure Saved (v : LocalVar) (b : Nat) (c : Chunk) (al : Nat) (z : Val) (f : Store) : Prop where
  bound : f.act.locals v.name = some b
  value : Encoded f.mem b 0 c al z

variable {c : Chunk} {al : Nat} {z : Val}

theorem Saved.keep (snap : Saved v b c al z f) (prior : PriorName s.locals.size v.name)
    (eq : Keeps M.base s.locals.size f g) : Saved v b c al z g := by
  obtain ⟨blk,get,rest⟩ := snap.value
  exact ⟨(eq.names _ prior).trans snap.bound,_,(eq.blocks b (.inr ⟨_,prior,snap.bound⟩)).trans get,rest⟩

theorem Saved.read {x : t.denoteIn env} (snap : Saved v b c al z f)
    (decl : f.act.localVar v.name = some v) (img : Image env Γ M.world t x v.type z)
    (data : DataType M.world v.type c al) :
    MeaningOf env Γ M.world t f (VerifiedCCde.read (varExpr v)) x :=
  img.read rfl (.named v) (Settles.read (data.readable decl) snap.value
    ((Settles.localVar (X := ⟨M.world.program,f.act⟩) (v := v) snap.bound).mono
      (by rintro _ rfl; exact ⟨_,rfl⟩)) (.named v))

theorem Domain.snapshot (h : Domain M Γ ρ R s names P)
    (name : v.name = s!"v{s.locals.size}") (lo : M.base ≤ b)
    (prior : PriorName (declared s v steps).locals.size v.name) :
    Domain M Γ ρ R (declared s v steps) names (fun f => P f ∧ Saved v b c al z f) := by
  apply (h.advance (Growth.declare name _)).enrich _
  · exact fun _ _ _ snap eq => snap.keep (M := M) prior eq
  · intro f pre snap r p hit off bs
    have ne : b ≠ p.b := by
      intro eq
      exact h.fresh pre name lo snap.bound (eq.symm ▸ h.roots f pre hit)
    exact ⟨snap.bound,snap.value.frame (.inl ne)⟩

theorem completion.weaken {I J : Invariant (ρ.denoteIn env)} (res : Output t)
    (imp : ∀ st f, I st f → J st f)
    {x : t.denoteIn env × ρ.denoteIn env} {k stk cfg}
    (post : completion (env := env) (ρ := ρ) I t x k stk cfg) :
    completion (env := env) (ρ := ρ) J t x k stk cfg := by
  cases res with
  | unit =>
    obtain ⟨g,eq,pre⟩ := post
    exact ⟨g,eq,imp _ _ pre⟩
  | scalar =>
    obtain ⟨g,n,rep,pre,eq⟩ := post
    exact ⟨g,n,rep,imp _ _ pre,eq⟩

end LeanGen.VerifiedCCde.Preservation
