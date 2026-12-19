import LeanGen.VerifiedCCde.Preservation.Frame

/-! Compose the evaluation of arbitrary operands with statement prefixes.
The second operand may allocate and initialize its own temporaries before the
first operand is read. Both computations use the same source state. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Semantics (Fault)

abbrev Assertion := Store → Prop
abbrev Meaning (α : Type) := Store → α → Prop

def Durable {α : Type} (base : Nat) (s : Context) (V : Meaning α) (f : Store) (x : α) : Prop :=
  ∀ g, Keeps base s.locals.size f g → V g x

def Evaluation {α : Type} (w : World) (base : Nat) (P : Assertion) (s t : Context)
    (x : Except Fault α) (V : Meaning α) : Prop :=
  s.locals.size ≤ t.locals.size ∧ ∃ code, Appends s t code ∧
    ∀ f, P f → ∀ tail k stk, Runs w x
      (fun a c => ∃ g, c = g.atStmt .null (.seq tail k) stk ∧
        P g ∧ Keeps base s.locals.size f g ∧ Durable base t V g a)
      (f.atStmt .null (.seq (code ++ tail) k) stk)

variable {α β γ : Type} {w : World} {base : Nat} {s t u : Context} {P Q : Assertion}
    {x : Except Fault α} {y : Except Fault β} {V : Meaning α} {W : Meaning β} {Z : Meaning γ}
    {a : α} {f g : Store}

theorem Durable.now (h : Durable base s V f a) : V f a := h f (.refl ..)

theorem Durable.advance (h : Durable base s V f a)
    (keep : Keeps base s.locals.size f g) (le : s.locals.size ≤ t.locals.size) :
    Durable base t V g a :=
  fun _ future => h _ (keep.trans (future.restrict le))

theorem Evaluation.immediate (h : ∀ f, P f → Durable base s V f a) :
    Evaluation w base P s s (.ok a) V :=
  ⟨(Nat.le_refl _), [], .refl _, fun f pre _ _ _ => Runs.ok ⟨f, rfl, pre, .refl .., h f pre⟩⟩

theorem Evaluation.bind {next : α → Except Fault β} (h : Evaluation w base P s t x V)
    (more : t.locals.size ≤ u.locals.size) {tailCode : List Stmt} (app : Appends t u tailCode)
    (k : ∀ a f, P f → Durable base t V f a → ∀ tail cont stk, Runs w (next a)
      (fun b c => ∃ g, c = g.atStmt .null (.seq tail cont) stk ∧
        P g ∧ Keeps base t.locals.size f g ∧ Durable base u W g b)
      (f.atStmt .null (.seq (tailCode ++ tail) cont) stk)) :
    Evaluation w base P s u (x >>= next) W := by
  obtain ⟨le, code, left, run⟩ := h
  refine ⟨Nat.le_trans le more, _, left.trans app, ?_⟩
  intro f pre tail cont stk
  rw [List.append_assoc]
  refine (run f pre _ _ _).bind ?_
  rintro a _ ⟨g, rfl, inv, keep, val⟩
  refine (k a g inv val tail cont stk).mono ?_
  rintro b _ ⟨d, rfl, post, right, value⟩
  exact ⟨_, rfl, post, keep.trans (right.restrict le), value⟩

theorem Evaluation.map (h : Evaluation w base P s t x V) (fn : α → β)
    (rule : ∀ g a, V g a → W g (fn a)) :
    Evaluation w base P s t (do return fn (← x)) W := by
  refine h.bind (Nat.le_refl _) (.refl _) ?_
  intro a f pre val tail k stk
  exact Runs.ok ⟨f, rfl, pre, .refl .., fun g keep => rule g a (val _ keep)⟩

theorem Evaluation.pair (h : Evaluation w base P s t x V) (r : Evaluation w base P t u y W)
    (fn : α → β → γ) (rule : ∀ g a b, V g a → W g b → Z g (fn a b)) :
    Evaluation w base P s u (do return fn (← x) (← y)) Z := by
  obtain ⟨le, _, app, right⟩ := r
  refine h.bind le app ?_
  intro a f pre first tail k stk
  refine (right f pre tail k stk).bind ?_
  rintro b _ ⟨g, rfl, post, keep, second⟩
  exact Runs.ok ⟨_, rfl, post, keep,
    fun d next => rule d a b (first.advance keep le d next) (second _ next)⟩

theorem Evaluation.yields {σ : Type} {run : σ → Except Fault α} {I : Invariant σ}
    (proof : ∀ st, Evaluation w base (I st) s t (run st) V) (initial : σ) :
    Yields w I s t run I V := by
  obtain ⟨_, _, app, _⟩ := proof initial
  refine ⟨_, app, ?_⟩
  intro st f pre tail k stk
  obtain ⟨_, code, eq, work⟩ := proof st
  cases app.unique eq
  refine (work f pre tail k stk).map ?_
  rintro a _ ⟨_, rfl, post, _, val⟩
  exact ⟨_, rfl, post, val.now⟩

/-- The extra assertion is available to the following computation even if it
allocates new temporary slots. The concrete generated code is fixed by the
two builder contexts, independently of the value. -/
theorem Evaluation.chain {next : α → Except Fault β} (h : Evaluation w base P s t x V)
    (witness : α)
    (k : ∀ a, Evaluation w base (fun f => P f ∧ Durable base t V f a) t u (next a) W) :
    Evaluation w base P s u (x >>= next) W := by
  obtain ⟨le, _, app, _⟩ := k witness
  refine h.bind le app ?_
  intro a f pre val tail cont stk
  obtain ⟨_, code, eq, work⟩ := k a
  cases app.unique eq
  refine (work f ⟨pre, val⟩ tail cont stk).mono ?_
  rintro b _ ⟨g, rfl, ⟨post, _⟩, keep, value⟩
  exact ⟨g, rfl, post, keep, value⟩

theorem Evaluation.frame {I : Assertion} (h : Evaluation w base P s t x V)
    (preserve : ∀ f g, I f → Keeps base s.locals.size f g → I g) :
    Evaluation w base (fun f => P f ∧ I f) s t x V := by
  obtain ⟨le, _, app, work⟩ := h
  refine ⟨le, _, app, ?_⟩
  rintro f ⟨pre, inv⟩ tail k stk
  refine (work f pre tail k stk).mono ?_
  rintro a _ ⟨g, rfl, post, keep, value⟩
  exact ⟨_, rfl, ⟨post, preserve _ _ inv keep⟩, keep, value⟩

def together (V : Meaning α) (W : Meaning β) : Meaning (α × β) :=
  fun f x => V f x.1 ∧ W f x.2

theorem Evaluation.pairWith {v : Context} {fn : α → β → Except Fault γ}
    (h : Evaluation w base P s t x V) (r : Evaluation w base P t u y W)
    (initial : α × β)
    (k : ∀ a b, Evaluation w base (fun f => P f ∧ Durable base u (together V W) f (a,b))
      u v (fn a b) Z) :
    Evaluation w base P s v (do fn (← x) (← y)) Z := by
  have operands := h.pair (Z := together V W) r Prod.mk fun _ _ _ l r => ⟨l,r⟩
  have run := operands.chain (next := fun ab => fn ab.1 ab.2) initial (fun ab => k ab.1 ab.2)
  cases x <;> cases y <;> exact run

end LeanGen.VerifiedCCde.Preservation
