import LeanGen.VerifiedCCde.Preservation.CallBindings
import LeanGen.VerifiedCCde.Preservation.Body

/-! A function entered by an internal call. On success, releasing its block preserves all incoming memory and the parameter cells. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open CdeTop.Operations (Derives)
open Native (Actual)

def NoVariables {env : Cde.Dim.Env} (R : Relation env) :=
  ∀ {ρ t a b}, R.exp ρ t a b → False

def Framed (w : World) (body : FunctionBody) (root : Store)
    (r : Cde.Scalar) (out : Except Semantics.Fault r.denote) :=
  ∀ k stk, Runs w out (fun x c =>
    ∃ (g : Store) (n : Nat) (bs : List Nat), Represents r x n ∧ g.act.fn = root.act.fn ∧
      Restores w root { g.release bs with act := root.act } ∧
      c = (.ret (.int n) (.seq [] (.endBlock bs k)) g.act stk g.mem,g.log))
    (root.atStmt body.body k stk)

variable {env : Cde.Dim.Env} {M : Session} {R S : Relation env} {s t : Context}
    {cs : Array Composite} {args : List Actual} {r : Cde.Scalar}
    {out : Except Semantics.Fault r.denote} {as : List Argument} {m : Mem}

theorem Entry.params
    (entry : Entry env r R {composites := cs} args out t)
    (none : NoVariables R) (defined : Defined R) (packet : Packet m args as) :
    t.params.toList = Argument.params 0 as := by
  obtain ⟨_,_,_,_,formals,code,_,built⟩ := entry.opened
  have grow : Growth _ t := static code
    (formals.fixed ⟨defined,fun h => False.elim (none h)⟩) built
  rw [grow.params,formals.params packet]
  rfl

theorem Formals.linked
    (formals : Formals env R {composites := cs} args S s)
    (calls : Calls M.world (Working M.world M.base M.root) R)
    (bindings : Bindings M.world M.base (Start M.world M.base M.root s.locals.size)
      s (objects env (vacant M) M.world) S)
    (dims : Dimensions M.world M.base (Start M.world M.base M.root s.locals.size) s env) :
    Domain M (vacant M) .empty S s [] (Start M.world M.base M.root s.locals.size) := by
  refine ⟨⟨?_,?_,?_⟩,rfl,Start.workspace,formals.calls calls,bindings,dims,?_,?_⟩
  · intro _ _ _ _ get; cases get
  · intro _ _ get; cases get
  · intro _ _ path; cases path
  · intro _ _ _ _ get; cases get
  · intro _ _ _ _ get; cases get

theorem Entry.framed
    (entry : Entry env r R {composites := cs} args out M.final)
    (none : NoVariables R) (calls : Calls M.world (Working M.world M.base M.root) R)
    (packet : Packet m args as) (stored : Stored M.root 0 as)
    (below : ∀ b blk, m.blocks b = some blk → b < M.base ∧ M.root.mem.blocks b = some blk)
    (eq : M.base = M.root.mem.next) (act : Activation M.base M.root)
    (body : M.root.act.body = functionBody M.final)
    (table : List.IsPrefix M.final.composites.toList M.layouts.toList)
    (fit : LayoutsFit M.root M.world M.final) :
    Framed M.world (functionBody M.final) M.root r out := by
  have known : Knows M.root 0 as := Knows.of_params (by
    rw [body]; exact entry.params none (Calls.defined calls) packet)
  obtain ⟨S,t,a,b,formals,code,rfl,built⟩ := entry.opened
  let P := Start M.world M.base M.root t.locals.size
  obtain ⟨bindings,dims⟩ := formals.callee (P := P)
    (storage := objects env (vacant M) M.world) M.lp packet stored known
    (fun f pre => pre.2.restrict (Nat.zero_le _)) below
    (fun bound => False.elim (none bound)) (by intro i e found; simp at found)
  have dom := formals.linked calls bindings dims
  have work := dom.execute (st := ()) code built (formals.names (by simp [ParameterNames]))
    formals.locals formals.block ⟨⟨.start act,.refl ..⟩,trivial⟩ body table fit
  intro k stk
  refine (work k stk).map ?_
  rintro x _ ⟨g,n,bs,rep,_,⟨⟨working,keep⟩,_⟩,rfl⟩
  refine ⟨g,n,bs,rep,working.future.fn,⟨rfl,working.act.memory,?_,?_⟩,rfl⟩
  · exact (working.future.changes act.below).lower (Nat.le_of_eq eq.symm)
  · intro b lt
    exact keep.blocks b (.inl (Nat.lt_of_lt_of_eq lt eq.symm))

theorem Entry.exported
    (entry : Entry env r R {composites := cs} args out M.final)
    (none : NoVariables R) (calls : Calls M.world (Working M.world M.base M.root) R)
    (given : Supplied M.base M.root 0 args) (act : Activation M.base M.root)
    (body : M.root.act.body = functionBody M.final)
    (table : List.IsPrefix M.final.composites.toList M.layouts.toList)
    (fit : LayoutsFit M.root M.world M.final) :
    BodyRuns M.world (functionBody M.final) M.root out r id (fun _ d => Inputs d 0 args) := by
  obtain ⟨S,t,a,b,formals,code,rfl,built⟩ := entry.opened
  let P := Start M.world M.base M.root t.locals.size
  obtain ⟨bindings,dims⟩ := formals.bindings (P := P)
    (storage := objects env (vacant M) M.world) M.lp
    (fun bound => False.elim (none bound)) (by intro i e found; simp at found)
    (fun f pre => pre.2.supplied given)
  have dom := formals.linked calls bindings dims
  intro k stk
  have run := dom.execute (st := ()) code built (formals.names (by simp [ParameterNames]))
    formals.locals formals.block ⟨⟨.start act,.refl ..⟩,trivial⟩ body table fit k stk
  refine run.map ?_
  rintro x _ ⟨g,n,bs,rep,post,_,rfl⟩
  exact ⟨g,n,bs,rep,(post.1.2.supplied given).inputs,rfl⟩

end LeanGen.VerifiedCCde.Preservation
