import LeanGen.VerifiedCCde.Preservation.PlacementCheck
import LeanGen.VerifiedCCde.Preservation.Static

/-! Function-wide facts, lexical storage and the statement invariant. The
mutable stack is separate from the immutable parameter and let bindings. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Cde (Region Ty Dim Suffix)
open VerifiedCC.Spike (AByte)

structure Session where
  world : World
  lp : LP64 world
  base : Nat
  root : Store
  final : Context
  host : Runtime world base root final

structure Sites (Γ : Atlas) (ρ : Region) : Prop where
  unique : Distinct Γ
  homes : ∀ {r p}, Γ.roots r = some p → Nonempty (Suffix r ρ)
  live : ∀ {r t}, Suffix (.local t r) ρ → Cde.Live r t

abbrev Session.layouts (M : Session) := M.world.program.comps M.root.act.unit

structure Span (M : Session) (names : List String) (s t : Context) : Prop where
  covers : Covers M.root M.final names s t
  fit : LayoutsFit M.root M.world t
  layouts : List.IsPrefix t.composites.toList M.layouts.toList

def HoldsState (env : Dim.Env) (M : Session) (Γ : Atlas) (ρ : Region) (P : Assertion) :
    Invariant (ρ.denoteIn env) :=
  fun st f => P f ∧ Stack env Γ M.world f.mem ρ st

structure Domain {env : Dim.Env} (M : Session) (Γ : Atlas) (ρ : Region)
    (R : Relation env) (s : Context) (names : List String) (P : Assertion) : Prop where
  sites : Sites Γ ρ
  unit : M.layouts = Γ.layouts
  workspace : Workspace M.world M.base M.root s.locals.size names P
  linked : Calls M.world (Working M.world M.base M.root) R
  bindings : Bindings M.world M.base P s (objects env Γ M.world) R
  dims : Dimensions M.world M.base P s env
  roots : ∀ f, P f → ∀ {r p}, Γ.roots r = some p → Protected M.base s.locals.size f p.b
  writes : ∀ f, P f → ∀ {r p}, Γ.roots r = some p → ∀ off bs,
    (∀ k n, r = CdeTop.ArrayScope k n → NumericBytes bs) → P { f with mem := writeBytes f.mem p.b off bs }

variable {env : Dim.Env} {M : Session} {Γ : Atlas} {ρ r : Region} {t : Ty}
    {R : Relation env} {s d u : Context} {names : List String} {P : Assertion}
    {m : Mem} {f g : Store} {st : ρ.denoteIn env}

theorem Span.left (h : Span M names s u) (last : Growth d u) : Span M names s d :=
  ⟨last.left h.covers,h.fit.restrict last.locals,last.layouts.trans h.layouts⟩

theorem Span.right (h : Span M names s u) (first : Growth s d) : Span M names d u :=
  ⟨first.right h.covers,h.fit,h.layouts⟩

theorem Stack.home (live : Stack env Γ M.world m ρ st) {p : Place}
    (path : Suffix (.local t r) ρ) (root : Γ.roots (.local t r) = some p) :
    ∃ x sz, Contents env Γ M.world m t x p sz := by
  induction path with
  | here =>
    obtain ⟨_,_,found,cell⟩ := live.1
    rw [root] at found
    cases found
    exact ⟨_,_,cell⟩
  | under _ ih => exact ih live.2

theorem Domain.fixed (h : Domain M Γ ρ R s names P) : Fixed R :=
  Fixed.fromBindings (Calls.defined h.linked) h.bindings

theorem Domain.advance (h : Domain M Γ ρ R s names P) (grow : Growth s u) :
    Domain M Γ ρ R u names P := by
  refine ⟨h.sites,h.unit,?_,h.linked,Bindings.advance h.bindings grow.size,?_,?_,h.writes⟩
  · exact ⟨h.workspace.working,h.workspace.slots,
      fun f g pre work keep => h.workspace.frame f g pre work (keep.restrict grow.size)⟩
  · intro i e found f pre g keep
    rw [grow.dimensions] at found
    exact h.dims i e found f pre g (keep.restrict grow.size)
  · intro f pre r p found
    exact (h.roots f pre found).mono grow.size

theorem Domain.keep (h : Domain M Γ ρ R s names P)
    (pre : HoldsState env M Γ ρ P st f) (keep : Keeps M.base s.locals.size f g) :
    Stack env Γ M.world g.mem ρ st :=
  pre.2.frame fun _ _ _ found => keep.blocks _ (h.roots f pre.1 found)

theorem Domain.state (h : Domain M Γ ρ R s names P) (st : ρ.denoteIn env) :
    Workspace M.world M.base M.root s.locals.size names (HoldsState env M Γ ρ P st) :=
  ⟨fun _ pre => h.workspace.working _ pre.1,fun _ pre => h.workspace.slots _ pre.1,
    fun _ _ pre work keep retain =>
      ⟨h.workspace.frame _ _ pre.1 work keep retain,h.keep pre keep⟩⟩

theorem Domain.scope (h : Domain M Γ ρ R s names P) (st : ρ.denoteIn env)
    (layouts : List.IsPrefix s.composites.toList M.layouts.toList) :
    Scope (memoryModel env Γ M.world M.lp M.base) R s (HoldsState env M Γ ρ P st) (ρ := ρ) st := by
  refine ⟨Calls.mono h.linked (fun f pre => h.workspace.working f pre.1),?_,fun i e found f pre => h.dims i e found f pre.1,?_,fun _ pre _ keep => h.keep pre keep⟩
  · intro _ _ _ _ bound
    obtain ⟨v,e,src,gen,val⟩ := h.bindings bound
    exact ⟨v,e,src,gen,fun f pre => val f pre.1⟩
  · intro f pre g keep
    have live := h.keep pre keep
    have unit := (h.workspace.working f pre.1).future.unit
    refine ⟨by rw [← h.unit]; exact layouts,?_,?_⟩
    · rw [keep.unit,unit]
      exact h.unit
    · intro t r p found
      obtain ⟨path⟩ := h.sites.homes found
      exact live.home (M := M) path found

theorem Domain.expression {a b} (h : Domain M Γ ρ R s names P)
    (derivation : CdeTop.Operations.Derives R (.exp ρ t) a b)
    {e : Expr} (gen : b.run s = .ok (e,u)) (space : Span M names s u)
    (st : ρ.denoteIn env) :
    Evaluation M.world M.base (HoldsState env M Γ ρ P st) s u (a st)
      (fun f => MeaningOf env Γ M.world t f e) := by
  have grow : Growth s u := static derivation h.fixed gen
  have scope := h.scope st (grow.layouts.trans space.layouts)
  have rule := expression_correct derivation st scope (Visible.refl _) gen
  exact rule.2 ((h.state st).supply M.lp M.host (Nat.le_refl _) space.covers)

end LeanGen.VerifiedCCde.Preservation
