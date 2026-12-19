import LeanGenTests.Effects.External

/-! Effects in unbounded loops, including zero fuel and nested loops. -/

set_option autoImplicit false

namespace LeanGenTests.Effects.While
open LeanGen LeanGen.Effects LeanGen.VerifiedCCde.Effects LeanGenTests.Effects.External

private def printAndDraw (C : Cde) (send : Perform Op C) {σ : Cde.Region}
    (x : C.Local σ .u64) : C.Stm σ .unit :=
  C.seq (send.emit .printInt args[C.cast .u32 (C.dref x)]) <|
    send.call .draw args[] fun next => C.assign x (C.cast .u64 next)

/-- Each draw supplies the next guard value. The native test feeds a stream
of nonzero words followed by a zero sentinel. -/
def untilZero : VerifiedCCde.Effects.Kernel Op [.base .u64] .u64 where
  build C send first :=
    C.withLocal first fun x =>
      C.seq (C.while_ (C.gt (C.dref x) (C.lit 0)) (printAndDraw C send x))
        (C.ret (C.dref x))
  construction := by
    intros
    simp only [printAndDraw]
    effect_derivation

def checked := compile "print_until_zero" sig untilZero

theorem correct {S : Type} (ctx : Spec.Ctx (StateM S)) {u : VerifiedCCde.Checked}
    (ok : checked = .ok u) :
    ∀ fuel, Agrees fuel "print_until_zero" untilZero (handler ctx) ⟨sig, handler ctx⟩ Eq u :=
  compile_correct (HandlersAgree.refl (handler ctx)) ok

/-- Draw from a list, returning zero at the end, and record the UInt32 output. -/
def scripted : Spec.Ctx (StateM (List UInt32 × List UInt32)) where
  random := ⟨fun (xs, log) => (xs.headD 0, xs.tail, log)⟩
  out := ⟨fun x => modify fun (xs, log) => (xs, log ++ [x])⟩

private abbrev test (x : UInt64 × Unit) : Except Semantics.Fault Bool :=
  .ok (decide (0 < x.1))

private abbrev step :=
  let env : Cde.Dim.Env := fun _ => 0
  printAndDraw (evaluator Op (List UInt32 × List UInt32) env) (perform env (handler scripted))
    (σ := .local .u64 .empty) (.here (fun _ => .ok Cde.Location.fst))

-- Returning from the local scope drops its cell and keeps the host state.
private theorem run_eq (first : UInt64) (xs log : List UInt32) (fuel : Nat) :
    (eval (handler scripted) untilZero first (xs, log) fuel).out =
      (runWhile test step fuel ((first, ()), xs, log)).out.map (fun y => (y.2.1.1,y.2.2)) := by
  change ((((runWhile test step fuel ((first, ()), xs, log)).bind
    (fun y => Result.lift (.ok (y.2.1.1,y.2)))).bind
    (fun y => Result.lift (.ok (y.1,y.2.1.2,y.2.2)))).bind
    (fun y => Result.lift (.ok (y.1,y.2.2)))).out = _
  generalize runWhile test step fuel ((first, ()), xs, log) = r
  rcases r with ⟨_,_ | _⟩ <;> rfl

/-- One iteration prints one word and consumes one draw. With enough fuel
the return value, console log and remaining input all agree with the spec. -/
theorem eval_eq_spec (first : UInt64) (draws log : List UInt32) (fuel : Nat)
    (enough : (Spec.printUntilZero first draws).2.length ≤ fuel) :
    let (result, printed) := Spec.printUntilZero first draws
    (eval (handler scripted) untilZero first (draws, log) fuel).out =
      .ok (result, draws.drop printed.length, log ++ printed) := by
  dsimp only
  rw [run_eq, show (Spec.printUntilZero first draws).1 = 0 from rfl]
  induction fuel using Nat.strongRecOn generalizing first draws log with
  | ind fuel ih =>
    rw [runWhile.eq_def]
    by_cases zero : first = 0
    · subst first
      simp [test,Spec.printUntilZero,Result.lift,Except.map]
    have pos := UInt64.pos_iff_ne_zero.mpr zero
    let next := (draws.headD 0).toUInt64
    have output : (Spec.printUntilZero first draws).2 =
        first.toUInt32 :: (Spec.printUntilZero next draws.tail).2 := by
      cases draws with
      | nil => simp [Spec.printUntilZero,zero,next]
      | cons x xs =>
        by_cases hx : x = 0
        · simp [Spec.printUntilZero,zero,next,hx]
        · have nz : x.toUInt64 ≠ 0 := fun h => hx (by simpa using congrArg UInt64.toUInt32 h)
          simp [Spec.printUntilZero,zero,next,hx,nz]
    rw [output,List.length_cons] at enough
    cases fuel with
    | zero => omega
    | succ n =>
      have append (tail : List UInt32) :
          log ++ first.toUInt32 :: tail = (log ++ [first.toUInt32]) ++ tail := by simp
      rw [output, List.length_cons, ← List.drop_tail, append]
      have cond : test (first, ()) = .ok true := by simp [test,pos]
      dsimp only
      rw [cond]
      exact ih n (Nat.lt_succ_self _) next draws.tail (log ++ [first.toUInt32])
        (Nat.le_of_succ_le_succ enough)

#guard checked.isOk
#guard
  let r := eval (handler (replay 0)) untilZero 0 (3, #[]) 0
  r.out.toOption == some (0, 3, #[]) && r.events.isEmpty
#guard
  let r := eval (handler (replay 0)) untilZero 7 (3, #[]) 1
  match r.out with
  | .error .timeout => r.events.map observation == [.printed 7,.drew 3]
  | _ => false
#guard
  let r := eval (handler (replay 0)) untilZero 7 (3, #[]) 2
  r.out.toOption == some (0, 0, #[7,drawMarker,3,drawMarker]) && Result.ticks r.path == 2

-- The guard sees a nonzero word whose low 32 bits print as zero.
#guard
  let r := eval (handler scripted) untilZero 0x100000000 ([0, 17], []) 1
  r.out.toOption == some (0, [17], [0])

-- The prelude of a failing guard aborts even without any fuel for the body.
private def badGuard : VerifiedCCde.Effects.Kernel Op [] .u64 where
  build C send :=
    C.seq (send.emit .printInt args[C.lit 7]) <|
      C.seq (C.while_ (C.check (C.bool false) (C.bool true)) <|
        send.emit .printInt args[C.lit 9])
        (C.ret (C.lit 1))
  construction := by effect_derivation

#guard (compile "bad_guard" sig badGuard).isOk
#guard
  let r := eval (handler Spec.seededCtx) badGuard () {seed := 0} 0
  match r.out with
  | .error .outOfBounds => r.events.map observation == [.printed 7]
  | _ => false

-- Two entries of the outer loop, each with a single nested entry.
private def nested : VerifiedCCde.Effects.Kernel Op [] .u64 where
  build C send :=
    C.withLocal (C.lit (k := .u64) 2) fun n =>
      C.seq (C.while_ (C.check (C.bool true) (C.gt (C.dref n) (C.lit 0))) <|
        C.seq (C.withLocal (C.dref n) fun x =>
          C.while_ (C.gt (C.dref x) (C.lit 0)) <|
            C.seq (send.emit .printInt args[C.cast .u32 (C.dref x)]) (C.assign x (C.lit 0)))
          (C.assign n (C.sub (C.dref n) (C.lit 1))))
        (C.seq (send.emit .printInt args[C.lit 10]) (C.ret (C.dref n)))
  construction := by effect_derivation

#guard (compile "nested" sig nested).isOk
#guard
  let r := eval (handler Spec.seededCtx) nested () {seed := 0} 3
  match r.out with
  | .error .timeout => r.events.map observation == [.printed 2] && Result.ticks r.path == 3
  | _ => false
#guard
  let r := eval (handler Spec.seededCtx) nested () {seed := 0} 4
  r.out.toOption == some (0, {seed := 0, printed := #[2,1,10]}) && Result.ticks r.path == 4

private def spin (silent : Bool) : VerifiedCCde.Effects.Kernel Op [] .u64 where
  build C send :=
    C.seq (C.while_ (C.bool true) <|
      if silent then C.unit else send.emit .printInt args[C.lit 42])
      (C.ret (C.lit 99))
  construction := by cases silent <;> simp only [Bool.false_eq_true,↓reduceIte] <;> effect_derivation

#guard (compile "silent_spin" sig (spin true)).isOk
#guard (compile "print_spin" sig (spin false)).isOk
#guard
  let r := eval (handler Spec.seededCtx) (spin false) () {seed := 0} 3
  match r.out with
  | .error .timeout =>
    r.events.map observation == [.printed 42,.printed 42,.printed 42] && Result.ticks r.path == 3
  | _ => false
#guard
  let r := eval (handler Spec.seededCtx) (spin true) () {seed := 0} 11
  match r.out with
  | .error .timeout => r.events.isEmpty && Result.ticks r.path == 11
  | _ => false

private def sink : Handler Op Unit
  | _, _, .draw, _, _ => (0, ())
  | _, _, .printInt, _, _ => ((), ())

private def printEvent : Event Op := Event.mk (result := none) .printInt args[42] ()

private def marks (silent : Bool) : Nat → List (Observation Op)
  | 0 => []
  | n+1 => .enter :: (if silent then [] else [.call printEvent]) ++ marks silent n

/-- Both loops exhaust every budget. The complete finite prefix records
exactly one body entry per unit, with one optional print for each entry. -/
private theorem spin_prefix (silent : Bool) (n : Nat) :
    eval sink (spin silent) () () n = ⟨marks silent n, .error .timeout⟩ := by
  let body : Unit × Unit → Computation Op (Unit × Unit × Unit) := fun s =>
    if silent then pure ((),s) else (Computation.record printEvent (pure ((),s)))
  let test : Unit → Except Semantics.Fault Bool := fun _ => .ok true
  have loop : runWhile test body n ((),()) = ⟨marks silent n, .error .timeout⟩ := by
    induction n with
    | zero => rw [runWhile.eq_def]; rfl
    | succ n ih =>
      rw [runWhile.eq_def]
      cases silent <;> simp [test,body,pure,Computation.lift,Computation.record,
        Result.bind,Result.prepend,Result.lift,Result.ticks,marks] at ih ⊢ <;> simp [ih]
  cases silent <;> change ((runWhile test body n ((),())).bind
    (fun x => Result.lift (.ok ((99 : UInt64),x.2)))).bind
    (fun x => Result.lift (.ok (x.1,x.2.2))) = _
  all_goals rw [loop]; rfl

end LeanGenTests.Effects.While
