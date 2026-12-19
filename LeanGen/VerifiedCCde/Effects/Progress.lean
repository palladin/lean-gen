import LeanGen.VerifiedCCde.Effects.Execution

/-! Turn arbitrarily long prefixes into one execution. At a pending client
request the handler determines the only permitted reply. For every other C
step, progress must hold for every evaluation order. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Effects

open LeanGen.Effects Preservation VerifiedCC.C VerifiedCC.Sem

variable {E : Family} {H α : Type} {w : World} {host : Host E H} {h : H} {c : Config}

private theorem output_injective : Function.Injective output := by
  intro x y eq
  cases x <;> cases y <;> simp_all [output]

private theorem Reply.same {x y : LeanGen.Effects.Event E} {p q : Config}
    (a : Reply w host.sig x c p) (b : Reply w host.sig y c q)
    (left : (host.handle x.op x.args h).1 = x.reply)
    (right : (host.handle y.op y.args h).1 = y.reply) : x = y := by
  obtain @⟨ps,r,op,xs,u⟩ := x
  obtain @⟨qs,t,op',ys,v⟩ := y
  obtain ⟨⟨bits,dx,_,_,_,_,_,_,_,rfl⟩,_⟩ := a
  obtain ⟨⟨bits',dy,_,_,_,_,_,_,_,eq⟩,_⟩ := b
  have wait := congrArg Prod.fst eq
  simp only [waiting,State.wait.injEq,List.cons.injEq,Frame.pending.injEq] at wait
  obtain ⟨⟨⟨name,args,_⟩,_⟩,_⟩ := wait
  obtain ⟨rfl,ty,same⟩ := host.sig.distinct op op' name
  obtain rfl := output_injective ty
  obtain rfl := eq_of_heq same
  obtain rfl := encoded_injective args
  dsimp only at dx dy left right
  rw [← left, ← right, ← dx, ← dy]

/-- One real C transition, with the host state threaded across client calls. -/
inductive Move (w : World) (host : Host E H) :
    H × Config → Option VerifiedCC.C.Event → H × Config → Prop where
  | internal {h c l d} (mv : w.next c l d) (inside : Internal l) :
      Move w host (h,c) l (h,d)
  | reply {h c d} {x : LeanGen.Effects.Event E}
      (ok : (host.handle x.op x.args h).1 = x.reply) (rep : Reply w host.sig x c d) :
      Move w host (h,c) (some (.extRet (replyAbi x.result x.reply) [])) ((host.handle x.op x.args h).2,d)

theorem Move.step {s t : H × Config} {l} (mv : Move w host s l t) :
    (openLTS w.program w.environment).step s.2 l t.2 := by
  cases mv with
  | internal step _ => exact step.1
  | reply _ rep => exact rep.2.1

/-- All permitted choices can continue for at least this many steps. -/
def Safe (w : World) (host : Host E H) : Nat → H × Config → Prop
  | 0, _ => True
  | n+1, s => (∃ l t, Move w host s l t) ∧ ∀ l t, Move w host s l t → Safe w host n t

variable {n : Nat} {s : H × Config} {P : Config → Prop}

private theorem Safe.weaken (run : Safe w host (n+1) s) : Safe w host n s := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih => exact ⟨run.1,fun l t mv => ih (run.2 l t mv)⟩

private theorem safe_advance (entry : Advances w P c)
    (post : ∀ d, P d → Safe w host n (h,d)) : Safe w host (n+1) (h,c) := by
  obtain ⟨⟨l,d,mv⟩,all⟩ := entry
  refine ⟨⟨_,_,.internal mv (all l d mv).1⟩,?_⟩
  intro e t step
  cases step with
  | internal next _ => exact post _ (all _ _ next).2
  | reply _ rep => exact False.elim (rep.no_step mv)

private theorem safe_reaches (r : Reaches w P c)
    (post : ∀ d, P d → Safe w host n (h,d)) : Safe w host n (h,c) := by
  induction r with
  | done p => exact post _ p
  | step mv inside _ ih =>
    exact Safe.weaken (safe_advance (P := fun d => Safe w host n (h,d))
      ⟨mv,fun l d step => ⟨inside l d step,ih l d step⟩⟩ fun _ p => p)

private theorem safe_reply {x : LeanGen.Effects.Event E} {d : Config}
    (ok : (host.handle x.op x.args h).1 = x.reply) (rep : Reply w host.sig x c d)
    (post : Safe w host n ((host.handle x.op x.args h).2,d)) :
    Safe w host (n+1) (h,c) := by
  refine ⟨⟨_,_,.reply ok rep⟩,?_⟩
  intro l t mv
  cases mv with
  | internal step _ => exact False.elim (rep.no_step step)
  | @reply _ _ q y other response =>
    obtain rfl := response.same rep other ok
    rw [rep.2.2 q response.2.1]
    exact post

/-- Each observed body entry guarantees at least one transition on every path. -/
theorem Walk.safe {xs : List (Observation E)} {A : H → Config → Prop}
    (run : Walk w host xs h A c) : Safe w host (Result.ticks xs) (h,c) := by
  induction xs generalizing h c with
  | nil => trivial
  | cons x xs ih =>
    cases x with
    | enter =>
      rw [Walk] at run
      exact safe_reaches run fun _ body => safe_advance body.2 fun _ => ih
    | call x =>
      rw [Walk] at run
      apply safe_reaches run
      rintro p ⟨ok,q,reply,next⟩
      exact Safe.weaken (safe_reply ok reply (ih next))

/-- The state sequence is a genuine infinite open-C execution and the handler
state sequence follows exactly the permitted transitions. -/
def Infinite (w : World) (host : Host E H) (h : H) (c : Config) : Prop :=
  ∃ r : InfExec (openLTS w.program w.environment) c, ∃ states : Nat → H,
    states 0 = h ∧ ∀ n, Move w host (states n, r.st n) (r.lbl n) (states (n+1), r.st (n+1))

theorem Safe.infinite (all : ∀ n, Safe w host n (h,c)) : Infinite w host h c := by
  let Live := {s : H × Config // ∀ n, Safe w host n s}
  have move : ∀ s : Live, ∃ l, ∃ t : Live, Move w host s.val l t.val := by
    intro s
    obtain ⟨l,d,mv⟩ := (s.property 1).1
    exact ⟨l,⟨d,fun n => (s.property (n+1)).2 l d mv⟩,mv⟩
  let label := fun s => (move s).choose
  let next := fun s => (move s).choose_spec.choose
  have step (s : Live) : Move w host s.val (label s) (next s).val :=
    (move s).choose_spec.choose_spec
  let path : Nat → Live := Nat.rec (motive := fun _ => Live) ⟨(h,c),all⟩ fun _ s => next s
  exact ⟨⟨fun n => (path n).val.2, fun n => label (path n), rfl,
    fun n => (step (path n)).step⟩, fun n => (path n).val.1, rfl, fun n => step (path n)⟩

/-- A timeout yields a concrete finite C trace to an enabled loop body.
All permitted execution orders make at least as many steps as fuel consumed. -/
theorem Observes.timeout {a : Result E α} {Q : α → H → Config → Prop}
    (run : Observes w host h n a Q c) (timed : a.out = .error .timeout) :
    Safe w host n (h,c) ∧ ∃ tr d, Star (openLTS w.program w.environment) c tr d ∧
      AtBody w (fun _ => True) d := by
  constructor
  · have progress := run.walk.safe
    rw [run.exhausted timed] at progress
    exact progress
  · obtain ⟨_,_,_,path,post⟩ := run.walk.trace
    rw [timed] at post
    obtain ⟨_,_,rest,entry⟩ := Reaches.trace post
    exact ⟨_,_,path.trans rest,entry⟩

/-- A single timeout gives a prefix. Timeouts at every bound give an
infinite execution, including when no external calls are made. -/
theorem Checks.infinite {a : Computation E α} {Q : α → H → Config → Prop}
    (runs : Checks w host h a Q c) (timeouts : ∀ n, (a.run n).out = .error .timeout) :
    Infinite w host h c :=
  Safe.infinite fun n => ((runs n).timeout (timeouts n)).1

end LeanGen.VerifiedCCde.Effects
