import LeanGen.Semantics
import LeanGen.Runtime
import VerifiedCCLogic.Exec

/-! Execution of a Cde invocation in the verified compiler's open C semantics.
All internal choices of the C semantics are universal. When control is with the
external runtime, select its actual response. Each selected response must also
be a step of the open semantics. In particular an absent response cannot prove
termination or divergence. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open VerifiedCC.C VerifiedCC.Logic VerifiedCC.Sem
open Semantics (Fault)

structure World where
  program : Linked
  environment : EnvSpec

abbrev Config := State × List Event

/-- All floating operations receive and return bit patterns through the integer ABI. -/
private def wordResult (x : UInt64) : Event := .extRet (some (.mk 64 x.toBitVec)) []

def response : String → List AbiVal → Option Event
  | "abort", [] => some (.abort [])
  | "lean_gen_cast", [.mk 64 k, .mk 64 x, .mk 64 y] =>
    some (wordResult (Runtime.cast (UInt64.ofBitVec k) (UInt64.ofBitVec x) (UInt64.ofBitVec y)))
  | "lean_gen_f32", [.mk 64 k, .mk 64 x, .mk 64 y] =>
    some (wordResult (Runtime.f32 (UInt64.ofBitVec k) (UInt64.ofBitVec x) (UInt64.ofBitVec y)))
  | "lean_gen_f64", [.mk 64 k, .mk 64 x, .mk 64 y] =>
    some (wordResult (Runtime.f64 (UInt64.ofBitVec k) (UInt64.ofBitVec x) (UInt64.ofBitVec y)))
  | _, _ => none

/-- The runtime returns immediately. The open semantics also allows a foreign
process to idle indefinitely, issue callbacks, or violate its contract. -/
def Selected : State → Option Event → Prop
  | .wait (.pending f args _ _ _ _ _ _ :: _) _, ev => ev.isSome ∧ ev = response f args
  | _, _ => True

def World.next (w : World) (c : Config) (l : Option Event) (d : Config) : Prop :=
  (openLTS w.program w.environment).step c l d ∧ Selected c.1 l

/-- Exclude a return to the host before the prescribed result and any unrelated I/O. -/
def Internal : Option Event → Prop
  | none | some (.extCall ..) | some (.extRet ..) | some (.abort ..) => True
  | _ => False

/-- A finite execution, universal over evaluation order and other C choices. -/
inductive Reaches (w : World) (Q : Config → Prop) : Config → Prop where
  | done {c} : Q c → Reaches w Q c
  | step {c} : (∃ l d, w.next c l d) →
      (∀ l d, w.next c l d → Internal l) →
      (∀ l d, w.next c l d → Reaches w Q d) → Reaches w Q c

/-- Every finite prefix must stay inside the invocation and make progress.
No silent or observable step may get stuck, go wrong or return to the caller. -/
def Advances (w : World) (P : Config → Prop) (c : Config) : Prop :=
  (∃ l d, w.next c l d) ∧ ∀ l d, w.next c l d → Internal l ∧ P d

def Forever (w : World) (c : Config) : Prop :=
  ∃ I : Config → Prop, I c ∧ ∀ s, I s → Advances w I s

def Aborted (c : Config) : Prop :=
  c.1 = .halted ∧ ∃ log, c.2 = log ++ [.extCall "abort" [], .abort []]

/-- Linkage and fuel errors are excluded from a well-formed, unbounded call. -/
def Runs {α : Type} (w : World) (out : Except Fault α) (Q : α → Config → Prop) (c : Config) : Prop :=
  match out with
  | .ok x => Reaches w (Q x) c
  | .error .outOfBounds => Reaches w Aborted c
  | .error .diverged => Forever w c
  | .error _ => False

variable {w : World} {P Q : Config → Prop} {c : Config} {α β : Type}

theorem Reaches.bind (h : Reaches w P c) (k : ∀ s, P s → Reaches w Q s) :
    Reaches w Q c := by
  induction h with
  | done hp => exact k _ hp
  | step progress inside _ ih => exact .step progress inside ih

theorem Reaches.mono (h : Reaches w P c) (k : ∀ s, P s → Q s) : Reaches w Q c :=
  h.bind fun s hp => .done (k s hp)

/-- Forget the runtime choice restriction. There is an actual upstream C trace to the postcondition. -/
theorem Reaches.trace (h : Reaches w Q c) :
    ∃ tr d, Star (openLTS w.program w.environment) c tr d ∧ Q d := by
  induction h with
  | done hp => exact ⟨[], _, .refl _, hp⟩
  | step progress _ _ ih =>
    obtain ⟨l, d, move⟩ := progress
    obtain ⟨tr, e, path, post⟩ := ih l d move
    exact ⟨_, e, .step move.1 path, post⟩

theorem Advances.mono (h : Advances w P c) (k : ∀ s, P s → Q s) : Advances w Q c :=
  ⟨h.1, fun l d hd => ⟨(h.2 l d hd).1, k d (h.2 l d hd).2⟩⟩

theorem Forever.unfold (h : Forever w c) : Advances w (Forever w) c := by
  obtain ⟨I, start, step⟩ := h
  exact (step c start).mono fun _ hs => ⟨I, hs, step⟩

theorem Forever.step (h : Advances w (Forever w) c) : Forever w c := by
  refine ⟨fun s => s = c ∨ Forever w s, .inl rfl, ?_⟩
  rintro s (rfl | hs)
  · exact h.mono fun _ => Or.inr
  · exact hs.unfold.mono fun _ => Or.inr

theorem Reaches.forever (h : Reaches w P c) (k : ∀ s, P s → Forever w s) : Forever w c := by
  induction h with
  | done hp => exact k _ hp
  | step progress inside _ ih =>
    exact .step ⟨progress, fun l d mv => ⟨inside l d mv, ih l d mv⟩⟩

/-- Coinduction at loop heads. A pass has to take a genuine C step before
reusing the invariant. A guard or body may itself diverge. -/
theorem Forever.loop (P : Config → Prop)
    (pass : ∀ s, P s → Advances w (Reaches w (fun t => P t ∨ Forever w t)) s)
    (start : P c) : Forever w c := by
  refine ⟨Reaches w (fun t => P t ∨ Forever w t), .done (.inl start), ?_⟩
  intro s hs
  cases hs with
  | done h =>
    rcases h with hp | hd
    · exact pass s hp
    · exact hd.unfold.mono fun _ ht => .done (.inr ht)
  | step progress inside next =>
    exact ⟨progress, fun l d mv => ⟨inside l d mv, next l d mv⟩⟩

theorem Reaches.thenRuns {out : Except Fault α} {post : α → Config → Prop}
    (h : Reaches w P c) (k : ∀ s, P s → Runs w out post s) : Runs w out post c := by
  cases out with
  | ok x => exact h.bind k
  | error err =>
    cases err with
    | diverged => exact h.forever k
    | outOfBounds => exact h.bind k
    | invalidProcedure | timeout =>
      obtain ⟨_, s, _, hs⟩ := h.trace
      exact k s hs

theorem Runs.bind {out : Except Fault α} {f : α → Except Fault β}
    {post : α → Config → Prop} {next : β → Config → Prop}
    (h : Runs w out post c) (k : ∀ x s, post x s → Runs w (f x) next s) :
    Runs w (out >>= f) next c := by
  cases out with
  | ok x => exact Reaches.thenRuns h (k x)
  | error err => cases err <;> exact h

theorem Runs.mono {out : Except Fault α} {post next : α → Config → Prop}
    (h : Runs w out post c) (k : ∀ x s, post x s → next x s) : Runs w out next c := by
  cases out with
  | ok x => exact Reaches.mono h (k x)
  | error err => cases err <;> exact h

/-- Divergence gives an infinite execution of the actual C transition system. -/
theorem Forever.infinite (h : Forever w c) :
    ∃ r : InfExec (openLTS w.program w.environment) c,
      ∀ n, Internal (r.lbl n) ∧ Selected (r.st n).1 (r.lbl n) := by
  let S := { x // Forever w x }
  have move : ∀ s : S, ∃ l, ∃ t : S, w.next s.val l t.val ∧ Internal l := by
    intro s
    obtain ⟨⟨l, d, hd⟩, all⟩ := s.property.unfold
    exact ⟨l, ⟨d, (all l d hd).2⟩, hd, (all l d hd).1⟩
  let label := fun s => (move s).choose
  let next := fun s => (move s).choose_spec.choose
  have step (s : S) : w.next s.val (label s) (next s).val ∧ Internal (label s) :=
    (move s).choose_spec.choose_spec
  let path : Nat → S := Nat.rec (motive := fun _ => S) ⟨c, h⟩ fun _ s => next s
  exact ⟨⟨fun n => (path n).val, fun n => label (path n), rfl,
    fun n => (step (path n)).1.1⟩, fun n => ⟨(step (path n)).2, (step (path n)).1.2⟩⟩

private theorem skipped_idle {s : State} {log : List Event} (h : ¬ Selected s none) :
    Step w.program w.environment log s none s := by
  cases s <;> try exact absurd trivial h
  rename_i stk _
  cases stk with
  | nil => exact absurd trivial h
  | cons f _ =>
    cases f with
    | pending => exact .envIdle
    | _ => exact absurd trivial h

/-- The compiler library's integer execution rules fit directly inside this
judgment. The only omitted silent step is a foreign self-loop. -/
theorem Reaches.of_exec {s : State} {log : List Event}
    (h : Exec w.program w.environment log (fun t => Q (t, log)) s) :
    Reaches w Q (s, log) := by
  induction h with
  | done post => exact .done post
  | @step s moves silent _ ih =>
    by_cases pick : Selected s none
    · obtain ⟨d, hs⟩ := moves
      refine .step ⟨none, (d, log), ⟨hs, by simp⟩, pick⟩ ?_ ?_
      · intro l c hc
        rw [silent l c.1 hc.1.1]
        trivial
      · rintro l ⟨d, log'⟩ ⟨⟨hd, hl⟩, _⟩
        obtain rfl := silent l d hd
        have eq : log' = log := by simpa using hl
        subst log'
        exact ih d hd
    · exact ih s (skipped_idle pick)

theorem Runs.of_exec {s : State} {log : List Event}
    {out : Except Fault α} {post : α → Config → Prop}
    (h : Exec w.program w.environment log (fun t => Runs w out post (t, log)) s) :
    Runs w out post (s, log) :=
  (Reaches.of_exec (w := w) (Q := Runs w out post) h).thenRuns fun _ ht => ht

theorem Runs.ok {x : α} {post : α → Config → Prop} (h : post x c) :
    Runs w (.ok x) post c := Reaches.done h

theorem Runs.map {out : Except Fault α} {f : α → β}
    {post : α → Config → Prop} {next : β → Config → Prop}
    (h : Runs w out post c) (k : ∀ x s, post x s → next (f x) s) :
    Runs w (out.map f) next c := by
  cases out with
  | ok x => exact Reaches.mono h (k x)
  | error err => cases err <;> exact h

theorem Runs.after {out : Except Fault α} {post next : α → Config → Prop}
    (h : Runs w out post c) (k : ∀ x s, post x s → Reaches w (next x) s) :
    Runs w out next c := by
  cases out with
  | ok x => exact Reaches.bind h (k x)
  | error err => cases err <;> exact h

end LeanGen.VerifiedCCde.Preservation
