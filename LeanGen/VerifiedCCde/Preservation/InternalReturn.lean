import LeanGen.VerifiedCCde.Preservation.Callee

/-! The internal C return rule retires both the compound block and the parameters and reinstates the caller's activation. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open VerifiedCC.Proof.CStep

def Store.beginCall (f : Store) (fn : FunctionDecl) (body : FunctionBody) : Store :=
  { f with act := Act.start f.act.unit fn body }

def Store.back (f d : Store) (bs ids : List Nat) : Store :=
  { (d.release bs).release ids with act := f.act }

variable {w : World} {f g d : Store} {fn : FunctionDecl} {body : FunctionBody}
    {as : List Argument} {ids bs : List Nat} {ec : ExprCont} {k : Cont} {stk : List Frame}
    {fp : Footprint} {r : Cde.Scalar} {out : Except Semantics.Fault r.denote}

theorem Store.begin_active (mem : ReadyMemory f.mem) :
    Activation f.mem.next (f.beginCall fn body) :=
  ⟨mem,Nat.le_refl _,(by intro _ _ eq; cases eq),by intro _ _ _ l; cases l⟩

theorem Placed.restore (bound : Placed (f.beginCall fn body) 0 as g ids)
    (post : Restores w g {d.release bs with act := g.act}) :
    Restores w f (f.back d bs ids) := by
  let endStore := d.release bs
  have act : Activation g.mem.next {endStore with act := g.act} :=
    ⟨post.memory,post.changes.next,
      fun eq => Nat.lt_of_lt_of_le (bound.active.bound eq) post.changes.next,bound.active.unique⟩
  have live : LiveDistinct endStore.mem ids := by
    refine ⟨bound.live.1,fun b mem => ?_⟩
    obtain ⟨blk,hb,alive⟩ := bound.live.2 b mem
    exact ⟨blk,(post.blocks _ (bound.fresh b mem).2).trans hb,alive⟩
  refine ⟨rfl,(act.release live).memory,?_,?_⟩
  · exact ((bound.changes w).trans (post.changes.lower bound.next)).trans
      (.release _ ids (fun b h => (bound.fresh b h).1))
  · intro b early
    have low := Nat.lt_of_lt_of_le early bound.next
    exact (freeAll_other (fun h => Nat.not_le_of_lt early (bound.fresh b h).1) endStore.mem).trans
      ((post.blocks b low).trans (bound.blocks b early))

theorem release_append (m : Mem) (ls rs : List Nat) :
    m.freeAll (ls ++ rs) = (m.freeAll ls).freeAll rs := by
  induction ls generalizing m with
  | nil => rfl
  | cons b ls ih =>
    rw [List.cons_append,Mem.freeAll]
    conv => rhs; arg 1; rw [Mem.freeAll]
    split <;> apply ih

def received (w : World) (f : Store) (ec : ExprCont) (k : Cont) (stk : List Frame)
    (r : Cde.Scalar) (x : r.denote) (state : Config) :=
  ∃ g n fp, Restores w f g ∧ Represents r x n ∧
    state = (.expr (.val (.int n) fp) ec k g.act stk g.mem, g.log)

theorem Framed.back (bound : Placed (f.beginCall fn body) 0 as g ids)
    (returns : ¬w.program.NoreturnFn fn)
    (run : Framed w body g r out) :
    Runs w out (received w f ec k stk r)
      (g.atStmt body.body (.endBlock ids .stop) (.internal (.hole fp) ec k f.act :: stk)) := by
  refine (run _ _).after ?_
  rintro x _ ⟨d,n,bs,rep,name,restored,rfl⟩
  have pass : Passable d.mem (.int n) := fun h => nomatch h
  have ret : ¬w.program.NoreturnFn d.act.fn := by rw [name,bound.fn]; exact returns
  apply Reaches.of_exec
  refine Exec.det (.retInternal pass .here) ?_ (.done ?_)
  · intro l s step
    cases step with
    | retInternal _ plug => cases plug; exact ⟨rfl,rfl⟩
    | retIndetUB bad => exact (bad pass).elim
    | retNoreturnUB bad => exact (ret bad).elim
    | retOut h | retOutUB h | retOutShareUB h => exact (h _ _ _ _ _ rfl).elim
  · refine ⟨_,_,fp.settleCall,bound.restore restored,rep,?_⟩
    simp only [Cont.scopes,List.append_nil,release_append]
    rfl

end LeanGen.VerifiedCCde.Preservation
