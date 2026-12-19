import LeanGen.VerifiedCCde.Preservation.InternalReturn
import LeanGen.VerifiedCCde.Preservation.Signature

/-! Resolve the function pointer, rule out foreign, volatile and variadic dispatch, and enter the actual definition on every evaluation order. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

structure InternalSite (w : World) (f : Store) (name : String) (fn : FunctionDecl)
    (body : FunctionBody) (b : Nat) : Prop where
  resolves : w.program.resolve f.act.unit name = some b
  memory : ∃ blk, f.mem.blocks b = some blk ∧ blk.alive ∧
    blk.kind = .function (some f.act.unit) name
  definition : w.program.funDefIn f.act.unit name = some (fn,body)
  fixed : fn.type.variadic = false
  returns : ¬w.program.NoreturnFn fn

variable {w : World} {f g : Store} {fn : FunctionDecl} {body : FunctionBody}
    {as : List Argument} {ids : List Nat} {ec : ExprCont} {k : Cont} {stk : List Frame}
    {rs : List RExpr} {fps : List Footprint} {name : String} {b : Nat} {args : Array Expr}
    {r : Cde.Scalar} {out : Except Semantics.Fault r.denote}

theorem InternalSite.allows {vs : List Val} (site : InternalSite w f name fn body b)
    (vals : valsOf rs = some (.ptr (.blk b 0) :: vs, fps)) : AllowsCall w f rs := by
  intro p vs fs id blk sym mem eq atId block kind
  rw [vals] at eq; cases eq
  cases atId
  obtain ⟨_,hb,_,internal⟩ := site.memory
  rw [hb] at block; cases block
  rw [internal] at kind; cases kind

def entered (f g : Store) (body : FunctionBody) (ids : List Nat) (fp : Footprint)
    (ec : ExprCont) (k : Cont) (stk : List Frame) :=
  State.stmt body.body (.endBlock ids .stop) g.act
    (.internal (.hole fp) ec k f.act :: stk) g.mem

theorem InternalSite.unique {l : Option Event} {s : State} {e : Expr}
    (site : InternalSite w f name fn body b)
    (plain : hasVolParam body = false)
    (ready : Arguments w f rs (.ptr (.blk b 0) :: as.map Argument.value))
    (vals : valsOf rs = some (.ptr (.blk b 0) :: as.map Argument.value, fps))
    (only : ∀ a' m' bs, BindParams w.program (Act.start f.act.unit fn body) f.mem
      body.params.toList (as.map Argument.value) a' m' bs →
      a' = g.act ∧ m' = g.mem ∧ bs = ids)
    (start : Starts w f e args fn.type rs ec k stk l s) :
    l = none ∧ s = entered f g body ids fps.flatten ec k stk := by
  obtain ⟨_,hb,_,internal⟩ := site.memory
  cases start with
  | external plug got _ addr block _ kind =>
    obtain ⟨eq,_⟩ := ready.callRoot plug
    rw [eq,vals] at got; cases got
    cases addr
    rw [hb] at block; cases block
    rw [internal] at kind; cases kind
  | internal plug got _ addr block _ kind found _ _ _ _ _ bound
  | internalVol plug got _ addr block _ kind found _ _ _ _ vol
  | internalVa plug got _ addr block _ kind found variadic =>
    obtain ⟨eq,rfl⟩ := ready.callRoot plug
    rw [eq,vals] at got; cases got
    cases addr
    rw [hb] at block; cases block
    rw [internal] at kind; cases kind
    rw [site.definition] at found
    cases found
    first
    | obtain ⟨rfl,rfl,rfl⟩ := only _ _ _ bound; exact ⟨rfl,rfl⟩
    | rw [plain] at vol; cases vol
    | rw [site.fixed] at variadic; cases variadic

theorem InternalSite.invoke (site : InternalSite w f name fn body b)
    (lp : LP64 w) (mem : ReadyMemory f.mem)
    (sig : fn.type = .mk (scalar r) (as.map Argument.type) false true)
    (params : body.params.toList = Argument.params 0 as)
    (pass : ∀ v ∈ as.map Argument.value, Passable f.mem v)
    (types : args.toList.map (·.ty) = as.map Argument.type)
    (eval : Arguments w f (args.toList.map RExpr.src) (as.map Argument.value))
    (run : ∀ g ids, Placed (f.beginCall fn body) 0 as g ids → Framed w body g r out)
    (hc : NotAsm ec) :
    Runs w out (received w f ec k stk r)
      (.expr (.src (callExpr name fn.type args)) ec k f.act stk f.mem,f.log) := by
  obtain ⟨g,ids,bound,bind,only⟩ := placeArguments lp
    (Store.begin_active (fn := fn) (body := body) mem) 0 as
  have ops : Arguments w f ((functionRef name fn.type :: args.toList).map RExpr.src)
      (.ptr (.blk b 0) :: as.map Argument.value) := .cons (.function site.resolves) eval
  have plain : hasVolParam body = false := by
    unfold hasVolParam; rw [params]; exact Argument.plainParams ..
  apply Runs.of_exec
  refine exec_call (fn := functionRef name fn.type) (w := w) (f := f) hc (ops.advance hc ?_)
  intro ts ready done
  obtain ⟨fps,vals,reads,_⟩ := ready.result done
  obtain ⟨_,block,alive,kind⟩ := site.memory
  have step : Starts w f (functionRef name fn.type) args fn.type ts ec k stk none
      (entered f g body ids fps.flatten ec k stk) := by
    refine .internal .here vals (noConflict_reads reads) rfl block alive kind site.definition
      site.fixed ?_ ?_ pass plain ?_
    · rw [sig]; exact Argument.functionType ..
    · rw [params,sig]
      have arg := Argument.arguments w.program f.act.unit as 0
      rw [← types,List.map_map] at arg
      exact arg
    · rw [params]; exact bind
  apply Exec.done
  refine Reaches.thenRuns (P := Runs w out (received w f ec k stk r))
    (ready.invoke hc done (site.allows vals) ⟨_,_,step⟩ ?_) (fun _ done => done)
  intro l s start
  rw [← params] at only
  obtain ⟨rfl,rfl⟩ := site.unique (g := g) (ids := ids) plain ready vals only start
  refine ⟨trivial,.done ?_⟩
  have ret := Framed.back (ec := ec) (k := k) (stk := stk) (fp := fps.flatten)
    bound site.returns (run g ids bound)
  unfold Store.atStmt at ret
  rw [bound.log] at ret
  simp only [Option.toList_none,List.append_nil]
  exact ret

end LeanGen.VerifiedCCde.Preservation
