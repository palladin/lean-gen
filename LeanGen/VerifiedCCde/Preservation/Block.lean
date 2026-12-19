import LeanGen.VerifiedCCde.Preservation.Statement

/-! A captured statement allocates all its declarations on each entry and
releases them on exit. Earlier Cde regions and bindings survive both steps. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Cde (Region Dim)
open CdeTop.Operations (Derives)
variable {env : Dim.Env} {M : Session} {Γ : Atlas} {R : Relation env} {ρ : Region}
    {s t : Context} {names : List String} {P : Assertion} {bs : List Nat}
    {st : ρ.denoteIn env} {f : Store}

abbrev inside (M : Session) (P : Assertion) (t : Context) (bs : List Nat) :=
  enterScope M.world M.base P t.block.names.toList bs

abbrev innerState (env : Dim.Env) (M : Session) (Γ : Atlas) (ρ : Region) (P : Assertion)
    (t : Context) (bs : List Nat) := HoldsState env M Γ ρ (inside M P t bs)

theorem Domain.captured (h : Domain M Γ ρ R s names P) : Domain M Γ ρ R (Preservation.inner s) names P :=
  ⟨h.sites,h.unit,h.workspace,h.linked,h.bindings,h.dims,h.roots,h.writes⟩

theorem Domain.withScope (h : Domain M Γ ρ R s names P) (t : Context) (bs : List Nat) :
    Domain M Γ ρ R s (names ++ t.block.names.toList) (inside M P t bs) := by
  refine ⟨h.sites,h.unit,h.workspace.nested _ _,h.linked,?_,
    fun i a get f pre => h.dims i a get f pre.1,fun f pre => h.roots f pre.1,?_⟩
  · intro _ _ _ _ bound
    obtain ⟨v,e,src,gen,val⟩ := h.bindings bound
    exact ⟨v,e,src,gen,fun f pre => val f pre.1⟩
  · rintro f ⟨pre,occ⟩ r p get off bytes plain
    exact ⟨h.writes f pre get off bytes plain,occ.retain (fun _ _ _ a => a.change ..)⟩

theorem Span.excludes (h : Span M names s (restored s t)) (id : String)
    (range : InRange s.locals.size t.locals.size id) : id ∉ names :=
  fun mem => range.excludes (h.covers.old _ ((h.covers.active _ range).mp mem))

theorem Span.nested (h : Span M names s (restored s t)) :
    Span M (names ++ t.block.names.toList) (inner s) t :=
  ⟨Covers.nested h.covers.table h.covers.uses h.excludes,h.fit,h.layouts⟩

theorem Span.addNames {extra : List String} (h : Span M names s t)
    (early : ∀ id ∈ extra, PriorName s.locals.size id) :
    Span M (names ++ extra) s t := by
  refine ⟨⟨h.covers.old,h.covers.table,h.covers.uses,?_⟩,h.fit,h.layouts⟩
  intro id range
  rw [List.mem_append,h.covers.active id range]
  exact or_iff_left (fun mem => range.excludes (early _ mem))

theorem Domain.enter (h : Domain M Γ ρ R s names P) (grow : Growth (inner s) t)
    (space : Span M names s (restored s t)) (pre : HoldsState env M Γ ρ P st f) :
    ∃ a m bs, AllocLocals M.world.program f.act f.mem t.block.names.toList a m bs ∧
      innerState env M Γ ρ P t bs st ⟨a,m,f.log⟩ := by
  have decl := grow.declared (w := M.world) space.covers.table space.fit
  obtain ⟨a,m,ids,alloc,work,keep,occ,protect⟩ :=
    decl.allocate M.lp (h.workspace.working f pre.1) grow.captured
  refine ⟨a,m,ids,alloc,⟨h.workspace.frame _ _ pre.1 work keep ?_,occ⟩,h.keep pre keep⟩
  exact fun id mem => protect _ (fun ins => space.excludes id (grow.captured.fresh _ ins) mem)

theorem Domain.leave (h : Domain M Γ ρ R s names P) (grow : Growth (inner s) t)
    (space : Span M names s (restored s t))
    (pre : innerState env M Γ ρ P t bs st f) :
    HoldsState env M Γ ρ P st (f.release bs) := by
  obtain ⟨⟨pre,occ⟩,stack⟩ := pre
  have work := h.workspace.working _ pre
  have keep := occ.keeps work.act grow.captured
  refine ⟨h.workspace.frame _ _ pre (work.release occ grow.captured.unique) keep ?_,h.keep ⟨pre,stack⟩ keep⟩
  intro id mem b a
  exact a.release (occ.separate work.act a.bound (fun ins =>
    space.excludes id (grow.captured.fresh _ ins) mem))

theorem Statement.block {a b}
    (derivation : Derives R (.stm ρ .unit) a b) (proof : Statement R a b)
    (dom : Domain M Γ ρ R s names P) (built : b.run (inner s) = .ok ((),t))
    (space : Span M names s (restored s t)) :
    Command M.world (HoldsState env M Γ ρ P) t.block.stmt a
      (resume (updated (HoldsState env M Γ ρ P))) := by
  have grow : Growth (inner s) t := static derivation dom.fixed built
  refine Command.block (innerState env M Γ ρ P t)
    (fun _ _ pre => dom.enter grow space pre) ?_
  intro bs
  have run := proof (dom.withScope t bs).captured built space.nested .unit
  rw [show emitted (inner s) t = t.block.statements.toList by simp [emitted,inner]] at run
  exact run.mono (fun _ _ h => h) (by
    rintro y k stk _ ⟨g,rfl,h⟩
    exact ⟨g,rfl,dom.leave grow space h⟩)

end LeanGen.VerifiedCCde.Preservation
