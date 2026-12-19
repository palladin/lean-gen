import LeanGen.VerifiedCCde.Effects.Call
import LeanGen.VerifiedCCde.Preservation.Induction

/-! Statement preservation with an additional source/host state invariant.
Ordinary fragments get the original preservation theorem unchanged. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Effects
open LeanGen.Effects Preservation LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic
open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)

variable {E : Family} {S H : Type} {host : Host E H} {rel : S → H → Prop}
    {env : Dim.Env} {R : Relation env} {ρ : Region} {t : Ty}

structure Valid (host : Host E H) (rel : S → H → Prop) {env : Dim.Env}
    (R : Relation env) {ρ : Region} {t : Ty}
    (a : LeanGen.Effects.Stmt E S env ρ t) (b : Stm ρ t) : Prop where
  growth : Fixed R → Builds b.run
  runs : ∀ ⦃M : Session⦄ ⦃Γ s u names P⦄, Services M.world M.base M.root M.final host → Domain M Γ ρ R s names P →
    b.run s = .ok ((),u) → Span M names s u → Output t →
    ∀ st h i, rel h i → ∀ f, HoldsState env M Γ ρ P st f →
    ∀ tail k stk, Checks M.world host i (a (st,h))
      (fun y j cfg => rel y.2.2 j ∧
        completion (env := env) (ρ := ρ) (HoldsState env M Γ ρ P) t
          (y.1,y.2.1) (.seq tail k) stk cfg)
      (f.atStmt .null (.seq (emitted s u ++ tail) k) stk)

theorem Valid.core {a b} (d : Derives R (.stm ρ t) a b) :
    Valid host rel R (liftStmt a) b := by
  refine ⟨static d,?_⟩
  intro M Γ s u names P _ dom code space res st h i hi f pre tail k stk
  apply Checks.lift
  exact (statement_correct d dom code space res st f pre tail k stk).map
    fun _ _ result => ⟨hi,result⟩

theorem Valid.seq {a : LeanGen.Effects.Stmt E S env ρ .unit} {b : Stm ρ .unit}
    {c : LeanGen.Effects.Stmt E S env ρ t} {d : Stm ρ t}
    (l : Valid host rel R a b) (r : Valid host rel R c d) :
    Valid host rel R ((evaluator E S env).seq a c) (backend.seq b d) := by
  constructor
  · intro fixed s val u code
    change (b.run >>= fun _ => d.run) s = _ at code
    obtain ⟨_,o,yes,no⟩ := bind_ok code
    exact (l.growth fixed yes).trans (r.growth fixed no)
  intro M Γ s u names P svc dom code space res st h i hi f pre tail k stk
  change (b.run >>= fun _ => d.run) s = _ at code
  obtain ⟨_,o,yes,no⟩ := bind_ok code
  have left := l.growth dom.fixed yes
  have right := r.growth dom.fixed no
  rw [(left.appended.trans right.appended).emitted,List.append_assoc]
  refine Checks.bind (f := fun x => c x.2)
    (l.runs svc dom yes (space.left right) .unit st h i hi f pre
      (emitted o u ++ tail) k stk) ?_
  rintro ⟨_,st',h'⟩ j _ ⟨related,g,rfl,post⟩
  exact r.runs svc (dom.advance left) no (space.right left) res st' h' j related g post tail k stk

theorem Evaluation.before {α β : Type} {w : World} {base : Nat} {I : Assertion}
    {x : Except Semantics.Fault α} {V : Meaning α} {s d : Context}
    {g : α → Computation E β} {Q : β → H → Config → Prop} {f : Store} {tail : List LeanCFrontend.Ast.Stmt}
    {k : Cont} {stk : List Frame} {i : H}
    (ev : Evaluation w base I s d x V) (pre : I f)
    (step : ∀ a z, x = .ok a → I z → Keeps base s.locals.size f z → V z a →
      Checks w host i (g a) Q (z.atStmt .null (.seq tail k) stk)) :
    Checks w host i (Computation.lift x >>= g) Q (f.atStmt .null (.seq (emitted s d ++ tail) k) stk) := by
  obtain ⟨_, _, app, run⟩ := ev
  rw [app.emitted]
  have result := run f pre tail k stk
  cases eq : x with
  | error e =>
    rw [eq] at result
    exact Checks.lift (out := .error e) (by cases e <;> exact result)
  | ok a =>
    rw [eq] at result
    refine Checks.of_reaches (Reaches.mono result ?_)
    rintro _ ⟨z,rfl,post,keep,val⟩
    exact step a z eq post keep val.now

end LeanGen.VerifiedCCde.Effects
