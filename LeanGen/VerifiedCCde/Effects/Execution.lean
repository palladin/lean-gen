import LeanGen.VerifiedCCde.Effects.Kernel
import LeanGen.VerifiedCCde.Preservation.Helper

/-! A trace of client calls interleaved with ordinary C execution. A request
ends in VerifiedCC's pending external call state. The selected reply must be
an actual transition of the open C semantics, with its event appended. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Effects
open LeanGen.Effects Preservation VerifiedCC.C VerifiedCC.Logic VerifiedCC.Sem
open LeanGen.Semantics (Fault)

variable {E H α β : Type}

/-- The selected host maps each imported operation to a state transition. -/
structure Host (E H : Type) where
  sig : Signature E
  handle : Handler E H

def words (args : Args) := [args.x, args.y, args.z]

/-- Every visible exchange starts at the matching call. The reply does not
touch the kernel's memory. Its logical state belongs to the handler. -/
def Reply (w : World) (sig : Signature E) (x : LeanGen.Effects.Event E)
    (p q : Config) : Prop :=
  let args := abiArgs (words x.args)
  let label := some (Event.extRet (some (abi x.reply)) [])
  (∃ log fp ec k a stk m,
    p = (waiting (sig.name x.op) args word (.hole fp) ec k a stk m,
      log ++ [.extCall (sig.name x.op) args])) ∧
  (openLTS w.program w.environment).step p label q ∧
  ∀ d, (openLTS w.program w.environment).step p label d → d = q

/-- The compiler enters a body block either directly under the while or
at the end of the extra block containing the guard's prelude. -/
def LoopCont : Cont → Prop
  | .loopWhile .. | .seq [] (.endBlock _ (.loopWhile ..)) => True
  | _ => False

/-- The guard has succeeded. All enabled steps enter the body, and at
least one such step must exist even when the observation stops here. -/
def AtBody (w : World) (post : Config → Prop) (c : Config) : Prop :=
  (∃ (f : Store) (b : VerifiedCCde.Block) (k : Cont) (stk : List Frame), c = f.atStmt b.stmt k stk ∧ LoopCont k) ∧
  Advances w post c

/-- The host selects replies, while all internal C choices are universal.
Each loop marker accounts for a real C transition, even in a silent loop. -/
def Walk (w : World) (host : Host E H) :
    List (Observation E) → H → (H → Config → Prop) → Config → Prop
  | [], h, Q, c => Q h c
  | .enter :: xs, h, Q, c => Reaches w (AtBody w (Walk w host xs h Q)) c
  | .call x :: xs, h, Q, c =>
    let step := host.handle x.op x.args h
    Reaches w (fun p => step.1 = x.reply ∧
      ∃ q, Reply w host.sig x p q ∧ Walk w host xs step.2 Q q) c

/-- A timeout is a finite prefix to the next enabled loop body. The other
outcomes retain the compiler's ordinary success, abort and divergence rules. -/
def Finish (w : World) (out : Except Fault α) (Q : α → Config → Prop) (c : Config) : Prop :=
  match out with
  | .error .timeout => Reaches w (AtBody w (fun _ => True)) c
  | _ => Runs w out Q c

/-- A finite observation matches the C execution. A timeout uses the entire
budget. A returning kernel may leave some of it unused. -/
structure Observes (w : World) (host : Host E H) (h : H) (fuel : Nat)
    (a : Result E α) (Q : α → H → Config → Prop) (c : Config) : Prop where
  bound : Result.ticks a.path ≤ fuel
  exhausted : a.out = .error .timeout → Result.ticks a.path = fuel
  walk : Walk w host a.path h (fun i => Finish w a.out (fun x => Q x i)) c

/-- Agreement for the same C configuration at every observation bound. -/
def Checks (w : World) (host : Host E H) (h : H) (a : Computation E α)
    (Q : α → H → Config → Prop) (c : Config) :=
  ∀ fuel, Observes w host h fuel (a.run fuel) Q c

variable {w : World} {host : Host E H} {h : H} {c : Config} {fuel : Nat}
    {a : Result E α} {b : Result E β} {P : Config → Prop}
    {Q : α → H → Config → Prop} {T : β → H → Config → Prop}

/-- Built-in steps cannot cross a pending client request. -/
theorem Reply.no_step {x : LeanGen.Effects.Event E} {sig : Signature E} {q : Config}
    (reply : Reply w sig x c q) {l d} (step : w.next c l d) : False := by
  obtain ⟨⟨log,fp,ec,k,act,stk,mem,rfl⟩,_⟩ := reply
  obtain ⟨_,some,eq⟩ := step
  rw [sig.fresh] at eq
  subst l
  contradiction

theorem Walk.append {xs ys : List (Observation E)} {A B : H → Config → Prop}
    (run : Walk w host xs h A c)
    (more : ∀ i p, A i p → Walk w host ys i B p) :
    Walk w host (xs ++ ys) h B c := by
  induction xs generalizing c h with
  | nil => exact more _ _ run
  | cons x xs ih =>
    cases x with
    | enter =>
      rw [Walk] at run
      rw [List.cons_append,Walk]
      exact run.mono fun _ e => ⟨e.1,e.2.mono fun _ => ih⟩
    | call x =>
      rw [Walk] at run
      rw [List.cons_append,Walk]
      refine run.mono ?_
      rintro p ⟨eq,q,mv,next⟩
      exact ⟨eq,q,mv,ih next⟩

theorem Walk.trace {xs : List (Observation E)} {A : H → Config → Prop}
    (run : Walk w host xs h A c) :
    ∃ tr d i, Star (openLTS w.program w.environment) c tr d ∧ A i d := by
  induction xs generalizing c h with
  | nil => exact ⟨[],c,h,.refl _,run⟩
  | cons x xs ih =>
    cases x with
    | enter =>
      rw [Walk] at run
      obtain ⟨_,_,path,_,advance⟩ := run.trace
      obtain ⟨l,d,mv⟩ := advance.1
      obtain ⟨_,z,i,rest,post⟩ := ih (advance.2 l d mv).2
      exact ⟨_,z,i,path.trans (.step mv.1 rest),post⟩
    | call x =>
      rw [Walk] at run
      obtain ⟨_,_,path,_,q,reply,next⟩ := run.trace
      obtain ⟨_,d,i,rest,post⟩ := ih next
      exact ⟨_,d,i,path.trans (.step reply.2.1 rest),post⟩

private theorem prefix_observes (pre : Reaches w P c)
    (k : ∀ d, P d → Observes w host h fuel a Q d) : Observes w host h fuel a Q c := by
  obtain ⟨_,d,_,ok⟩ := pre.trace
  refine ⟨(k d ok).bound,(k d ok).exhausted,?_⟩
  have post := fun d p => (k d p).walk
  clear k
  obtain ⟨xs,out⟩ := a
  cases xs with
  | cons x xs => cases x <;> exact pre.bind post
  | nil =>
    change Finish w out _ c
    change ∀ d, P d → Finish w out _ d at post
    unfold Finish at post ⊢
    split at post <;> first | exact pre.bind post | exact pre.thenRuns post

theorem Observes.lift {out : Except Fault α} (run : Runs w out (fun x => Q x h) c) :
    Observes w host h fuel (Result.lift out) Q c := by
  refine ⟨Nat.zero_le _,?_,?_⟩
  · intro eq
    change out = _ at eq
    subst out
    contradiction
  · cases out with
    | ok => exact run
    | error e => cases e <;> first | exact run | contradiction

theorem Observes.trace {x : α} (run : Observes w host h fuel a Q c) (ok : a.out = .ok x) :
    ∃ tr d i, Star (openLTS w.program w.environment) c tr d ∧ Q x i d := by
  have walk := run.walk
  rw [ok] at walk
  obtain ⟨_,_,i,path,done⟩ := walk.trace
  obtain ⟨_,d,rest,post⟩ := Reaches.trace done
  exact ⟨_,d,i,path.trans rest,post⟩

theorem Observes.bind (run : Observes w host h fuel a Q c) {f : α → Result E β}
    (more : ∀ x h' d, Q x h' d →
      Observes w host h' (fuel - Result.ticks a.path) (f x) T d) :
    Observes w host h fuel (a.bind f) T c := by
  obtain ⟨xs,out⟩ := a
  cases out with
  | error err =>
    refine ⟨run.bound,?_,?_⟩
    · intro eq
      have e : err = .timeout := Except.error.inj eq
      subst err
      exact run.exhausted rfl
    · cases err <;> exact run.walk
  | ok x =>
    obtain ⟨_,d,i,_,post⟩ := run.trace rfl
    have first : Result.ticks xs ≤ fuel := run.bound
    have last := more x i d post
    change Observes _ _ _ _ ((f x).prepend xs) _ _
    constructor
    · have le : Result.ticks (f x).path ≤ fuel - Result.ticks xs := last.bound
      simp only [Result.prepend,Result.ticks_append]
      omega
    · intro timeout
      have eq : Result.ticks (f x).path = fuel - Result.ticks xs := last.exhausted timeout
      simp only [Result.prepend,Result.ticks_append]
      omega
    · apply Walk.append (xs := xs) (ys := (f x).path) run.walk
      exact fun i d pre => (prefix_observes pre (more x i)).walk

/-- Consuming one unit witnesses the actual step into a loop body. -/
theorem Observes.enter
    (pre : Reaches w (AtBody w (Observes w host h fuel a Q)) c) :
    Observes w host h (fuel + 1) (a.prepend [.enter]) Q c := by
  obtain ⟨_,_,_,_,advance⟩ := pre.trace
  obtain ⟨l,d,mv⟩ := advance.1
  have next := (advance.2 l d mv).2
  refine ⟨Nat.succ_le_succ next.bound,fun eq => congrArg Nat.succ (next.exhausted eq),?_⟩
  exact pre.mono fun _ e => ⟨e.1,e.2.mono fun _ r => r.walk⟩

theorem Observes.after {Q' : α → H → Config → Prop}
    (run : Observes w host h fuel a Q c)
    (post : ∀ x i d, Q x i d → Reaches w (Q' x i) d) :
    Observes w host h fuel a Q' c := by
  refine ⟨run.bound,run.exhausted,?_⟩
  rw [← List.append_nil a.path]
  apply Walk.append run.walk
  intro i d r
  generalize a.out = out at r ⊢
  cases out with
  | ok x => exact Reaches.bind r (post x i)
  | error e => cases e <;> exact r

section
variable {a : Computation E α}

/-- Internal C execution composes with the effect trace at every fuel bound. -/
theorem Checks.of_reaches (pre : Reaches w (Checks w host h a Q) c) :
    Checks w host h a Q c := fun n => prefix_observes pre fun _ run => run n

theorem Checks.of_exec {s : State} {log : List VerifiedCC.C.Event}
    (pre : Exec w.program w.environment log (fun t => Checks w host h a Q (t,log)) s) :
    Checks w host h a Q (s,log) :=
  Checks.of_reaches (Reaches.of_exec pre)

/-- Use a single ordinary C rule before an effectful continuation. -/
theorem Checks.pre {d : Config}
    (step : ∀ P : Config → Prop, Runs w (.ok ()) (fun _ => P) d →
      Runs w (.ok ()) (fun _ => P) c) (next : Checks w host h a Q d) :
    Checks w host h a Q c :=
  Checks.of_reaches (step _ (Runs.ok next))

theorem Checks.lift {out : Except Fault α} (run : Runs w out (fun x => Q x h) c) :
    Checks w host h (Computation.lift out) Q c := fun _ => Observes.lift run

theorem Checks.ok {x : α} (done : Q x h c) : Checks w host h (pure x) Q c :=
  Checks.lift (Runs.ok done)

theorem Checks.bind (run : Checks w host h a Q c) {f : α → Computation E β}
    (more : ∀ x h' d, Q x h' d → Checks w host h' (f x) T d) :
    Checks w host h (a >>= f) T c := fun n =>
  (run n).bind (f := fun x => (f x).run (n - Result.ticks (a.run n).path))
    fun x i d post => more x i d post _

theorem Checks.after {Q' : α → H → Config → Prop}
    (run : Checks w host h a Q c) (post : ∀ x i d, Q x i d → Reaches w (Q' x i) d) :
    Checks w host h a Q' c := fun n => (run n).after post

theorem Checks.mono {Q' : α → H → Config → Prop}
    (run : Checks w host h a Q c) (imp : ∀ x i d, Q x i d → Q' x i d) :
    Checks w host h a Q' c := run.after fun x i d p => .done (imp x i d p)

end

end LeanGen.VerifiedCCde.Effects
