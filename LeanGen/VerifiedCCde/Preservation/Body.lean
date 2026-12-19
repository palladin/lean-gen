import LeanGen.VerifiedCCde.Preservation.Induction

/-! From an arbitrary statement derivation to the actual emitted function body, including parameter binding and block entry. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)
variable {env : Dim.Env} {M : Session} {Γ : Atlas} {R : Relation env} {ρ : Region}
    {s : Context} {P : Assertion} {r : Cde.Scalar} {st : ρ.denoteIn env}
    {args : List Native.Actual}

theorem Domain.execute {a b} (dom : Domain M Γ ρ R s [] P)
    (code : Derives R (.stm ρ (.scalar r)) a b) (built : b.run s = .ok ((),M.final))
    (params : ParameterNames s) (none : s.locals = #[]) (start : s.block = {})
    (entry : HoldsState env M Γ ρ P st M.root)
    (body : M.root.act.body = functionBody M.final)
    (table : List.IsPrefix M.final.composites.toList M.layouts.toList)
    (fit : LayoutsFit M.root M.world M.final)
    (k : Cont) (stk : List Frame) :
    Runs M.world (a st) (fun x c => ∃ (g : Store) (n : Nat) (bs : List Nat), Represents r x.1 n ∧
      HoldsState env M Γ ρ P x.2 g ∧ HoldsState env M Γ ρ P x.2 (g.release bs) ∧
      c = (.ret (.int n) (.seq [] (.endBlock bs k)) g.act stk g.mem,g.log))
      (M.root.atStmt (functionBody M.final).body k stk) := by
  have grow : Growth s M.final := static code dom.fixed built
  have space : Span M [] s (restored s M.final) := by
    refine ⟨⟨by simp [Older,start],grow.table none params body,fun _ h => h,?_⟩,fit,?_⟩
    · simp [restored,start]
    · exact table
  have eq : inner s = s := by unfold inner; rw [← start]
  have inside : Growth (inner s) M.final := by rw [eq]; exact grow
  obtain ⟨act,mem,ids,alloc,pre⟩ := dom.enter inside space entry
  have run := statement_correct code (dom.withScope M.final ids).captured
    (by rw [eq]; exact built) space.nested (.scalar r)
  rw [show emitted (inner s) M.final = M.final.block.statements.toList by simp [emitted,inner]] at run
  apply Runs.of_exec
  refine exec_block alloc (.done ?_)
  have step := run st _ pre [] (.endBlock ids k) stk
  rw [List.append_nil] at step
  refine step.mono ?_
  rintro x _ ⟨g,n,rep,post,rfl⟩
  exact ⟨g,n,ids,rep,⟨post.1.1,post.2⟩,dom.leave inside space post,rfl⟩

theorem Domain.function {a b} (dom : Domain M Γ ρ R s [] P)
    (code : Derives R (.stm ρ (.scalar r)) a b) (built : b.run s = .ok ((),M.final))
    (params : ParameterNames s) (none : s.locals = #[]) (start : s.block = {})
    (entry : HoldsState env M Γ ρ P st M.root)
    (body : M.root.act.body = functionBody M.final)
    (table : List.IsPrefix M.final.composites.toList M.layouts.toList)
    (fit : LayoutsFit M.root M.world M.final)
    {α : Type} (pack : r.denote × ρ.denoteIn env → α) (result : α → r.denote)
    (data : α → Store → Prop)
    (exit : ∀ x f, HoldsState env M Γ ρ P x.2 f → result (pack x) = x.1 ∧ data (pack x) f) :
    BodyRuns M.world (functionBody M.final) M.root ((a st).map pack) r result data := by
  intro k stk
  have step := dom.execute code built params none start entry body table fit k stk
  refine step.map ?_
  rintro x _ ⟨g,n,bs,rep,post,_,rfl⟩
  obtain ⟨eq,data'⟩ := exit x g post
  exact ⟨g,n,bs,eq.symm ▸ rep,data',rfl⟩

def vacant (M : Session) : Atlas := ⟨fun _ => none,M.layouts⟩

theorem Formals.domain (h : Formals env (empty env) {} args R s)
    (given : Supplied M.base M.root 0 args) :
    Domain M (vacant M) .empty R s [] (Start M.world M.base M.root s.locals.size) := by
  have dims : Dimensions M.world M.base (Start M.world M.base M.root s.locals.size) {} env := by
    intro i e found; simp at found
  obtain ⟨bind,ds⟩ := h.bindings M.lp (storage := objects env (vacant M) M.world)
    Bindings.empty dims (fun _ pre => pre.2.supplied given)
  refine ⟨⟨?_,?_,?_⟩,rfl,Start.workspace,h.calls (fun h => False.elim h),bind,ds,?_,?_⟩
  · intro _ _ _ _ get; cases get
  · intro _ _ get; cases get
  · intro _ _ path; cases path
  · intro _ _ _ _ get; cases get
  · intro _ _ _ _ get; cases get

theorem Entry.runs {value : Except Semantics.Fault r.denote}
    (entry : Entry env r (empty env) {} args value M.final)
    (given : Supplied M.base M.root 0 args) (act : Activation M.base M.root)
    (body : M.root.act.body = functionBody M.final)
    (table : M.layouts = M.final.composites) (fit : LayoutsFit M.root M.world M.final) :
    BodyRuns M.world (functionBody M.final) M.root value r id (fun _ d => Inputs d 0 args) := by
  obtain ⟨S,t,a,b,formals,code,rfl,built⟩ := entry.opened
  obtain ⟨params,none,_⟩ := formals.initial
  have dom := formals.domain (M := M) given
  exact dom.function (st := ()) code built params none formals.block
    ⟨⟨.start act,.refl ..⟩,trivial⟩ body
    (by rw [table]; exact List.prefix_refl _) fit Prod.fst id (fun _ d => Inputs d 0 args)
    (fun _ _ h => ⟨rfl,(h.1.2.supplied given).inputs⟩)

end LeanGen.VerifiedCCde.Preservation
