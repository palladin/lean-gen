import LeanGen.LLVM.Correctness

/-! Composition of execution fragments at statement, branch, and loop boundaries. -/

set_option autoImplicit false
namespace LeanGen.LLVM.Preservation

/-- The state at an instruction boundary inside one function. -/
structure Configuration where
  frame : Eval.Frame
  memory : Eval.Memory

abbrev Configuration.run (c : Configuration) (w : SizeWidth) (p : Program) (stack : Eval.Stack) (fuel : Nat) :=
  Eval.run w p fuel c.frame stack c.memory

variable {w : SizeWidth} {p : Program} {stack : Eval.Stack}

/-- A fragment consumes exactly this many IR instructions before reaching its continuation. -/
def Steps (w : SizeWidth) (p : Program) (stack : Eval.Stack) (a b : Configuration) (cost : Nat) : Prop :=
  ∀ fuel, a.run w p stack (fuel + cost) = b.run w p stack fuel

/-- The fuel budget need not cover a full fragment to observe that it is still running. -/
theorem Steps.insufficient {a b : Configuration} {steps fuel : Nat} (h : Steps w p stack a b steps)
    (bound : fuel ≤ steps) : a.run w p stack fuel = .error .outOfFuel := by
  apply Eval.run_outOfFuel_of_le bound
  have zero := h 0
  rw [Nat.zero_add] at zero
  exact zero.trans rfl

theorem Steps.trans {a b c : Configuration} {i j : Nat}
    (left : Steps w p stack a b i) (right : Steps w p stack b c j) : Steps w p stack a c (i + j) := by
  intro fuel
  rw [show fuel + (i + j) = (fuel + j) + i by omega, left, right]

/-- Match a source result against an IR fragment. On success, the postcondition relates the
source result to the next IR frame and heap. Faults and divergence are observable at entry. -/
def RunsTo {α : Type} (w : SizeWidth) (p : Program) (stack : Eval.Stack) (entry : Configuration)
    (result : Except Semantics.Fault α) (post : α → Configuration → Prop) (minimum : Nat := 0) : Prop :=
  match result with
  | .ok x => ∃ cost after, minimum ≤ cost ∧ Steps w p stack entry after cost ∧ post x after
  | .error .outOfBounds => ∃ cost, entry.run w p stack cost = .error .aborted
  | .error .diverged => ∀ fuel, entry.run w p stack fuel = .error .outOfFuel
  | .error .timeout | .error (.invalidProcedure _) => False

variable {α β σ : Type}

theorem Steps.prepend {entry mid : Configuration} {result : Except Semantics.Fault α}
    {post : α → Configuration → Prop} {steps floor required : Nat} (first : Steps w p stack entry mid steps)
    (rest : RunsTo w p stack mid result post floor) (minimum : required ≤ steps + floor) :
    RunsTo w p stack entry result post required := by
  cases result with
  | ok x =>
    obtain ⟨n, out, lower, h, ok⟩ := rest
    exact ⟨steps+n, out, by omega, first.trans h, ok⟩
  | error e => cases e with
    | outOfBounds => obtain ⟨fuel, h⟩ := rest; exact ⟨fuel + steps, (first fuel).trans h⟩
    | diverged =>
      intro fuel
      apply Eval.run_outOfFuel_of_le (Nat.le_add_right fuel steps)
      exact (first fuel).trans (rest fuel)
    | timeout | invalidProcedure => exact rest

private theorem RunsTo.prepend {entry mid : Configuration} {result : Except Semantics.Fault α}
    {post : α → Configuration → Prop} {steps : Nat} (first : Steps w p stack entry mid steps)
    (rest : RunsTo w p stack mid result post) : RunsTo w p stack entry result post :=
  first.prepend rest (Nat.zero_le _)

/-- A source bind uses the same continuation for every machine state reached by its first part. -/
theorem RunsTo.bindSteps {entry : Configuration} {x : Except Semantics.Fault α} {f : α → Except Semantics.Fault β}
    {middle : α → Configuration → Prop} {post : β → Configuration → Prop} {a b : Nat}
    (first : RunsTo w p stack entry x middle a)
    (next : ∀ v atMid, middle v atMid → RunsTo w p stack atMid (f v) post b) :
    RunsTo w p stack entry (x >>= f) post (a + b) := by
  cases x with
  | ok v =>
    obtain ⟨_, mid, lower, h, ready⟩ := first
    exact h.prepend (next v mid ready) (by omega)
  | error e => cases e <;> exact first

theorem RunsTo.bind {entry : Configuration} {x : Except Semantics.Fault α} {f : α → Except Semantics.Fault β}
    {middle : α → Configuration → Prop} {post : β → Configuration → Prop}
    (first : RunsTo w p stack entry x middle)
    (next : ∀ a atMid, middle a atMid → RunsTo w p stack atMid (f a) post) :
    RunsTo w p stack entry (x >>= f) post := first.bindSteps next

theorem RunsTo.post {c : Configuration} {x : Except Semantics.Fault α} {P Q : α → Configuration → Prop}
    {minimum : Nat} (h : RunsTo w p stack c x P minimum) (change : ∀ a out, P a out → Q a out) :
    RunsTo w p stack c x Q minimum := by
  cases x with
  | ok a => obtain ⟨n, out, lo, move, done'⟩ := h; exact ⟨n, out, lo, move, change a out done'⟩
  | error e => cases e <;> exact h

/-- One successful iteration either exits at the current state or starts the next iteration. -/
inductive LoopEdge (σ : Type) where
  | exit (state : σ)
  | repeat (state : σ)

/-- Source effect of traversing a while-loop header and its selected arm. -/
def LoopEdge.iteration (test : Semantics.Exp σ .bool) (body : Semantics.Stm σ .unit) (s : σ) :
    Except Semantics.Fault (LoopEdge σ) := do
  if ← test s then return .repeat (← body s).2 else return .exit s

/-- Match the two possible destinations of a loop edge. -/
def LoopEdge.matches (header exit : σ → Configuration → Prop) : LoopEdge σ → Configuration → Prop
  | .exit s => exit s
  | .repeat s => header s

/-- If one passage through the compiled header either exits, faults, or takes a positive number
of instructions back to the header, the whole IR loop implements the source least fixed point. -/
theorem runsTo_while {test : Semantics.Exp σ .bool} {body : Semantics.Stm σ .unit}
    {header exit : σ → Configuration → Prop}
    (one : ∀ s c, header s c → RunsTo w p stack c (LoopEdge.iteration test body s) (LoopEdge.matches header exit) 1)
    (s : σ) (entry : Configuration) (start : header s entry) :
    RunsTo w p stack entry (Semantics.whileLoop test body s) (fun result => exit result.2) := by
  by_cases diverges : Semantics.whileLoop test body s = .error .diverged
  · rw [diverges]
    intro fuel
    induction fuel using Nat.strongRecOn generalizing s entry with
    | ind fuel ih =>
      have part := one s entry start
      cases guard : test s with
      | error e =>
        rw [Semantics.whileLoop.eq_1, guard] at diverges
        cases diverges
        simp [LoopEdge.iteration, guard] at part
        exact part fuel
      | ok b => cases b with
        | false => rw [Semantics.whileLoop_stop _ _ _ guard] at diverges; contradiction
        | true => cases step : body s with
          | error e =>
            rw [Semantics.whileLoop.eq_1, guard, step] at diverges
            cases diverges
            simp [LoopEdge.iteration, guard, step] at part
            exact part fuel
          | ok pair =>
            obtain ⟨u, t⟩ := pair
            cases u
            rw [Semantics.whileLoop_step test body s t guard step] at diverges
            simp [LoopEdge.iteration, guard, step] at part
            obtain ⟨n, next, positive, move, back⟩ := part
            by_cases short : fuel ≤ n
            · exact move.insufficient short
            · rw [← Nat.sub_add_cancel (by omega : n ≤ fuel), move]
              exact ih (fuel - n) (by omega) t next back diverges
  · have trace := Semantics.whileLoop_trace rfl diverges
    generalize h : Semantics.whileLoop test body s = result at trace ⊢
    clear h diverges
    induction trace generalizing entry with
    | stop guard =>
      have part := one _ entry start
      simp [LoopEdge.iteration, guard] at part
      obtain ⟨n, out, _, move, exited⟩ := part
      exact ⟨n, out, Nat.zero_le _, move, exited⟩
    | testFault guard =>
      have part := one _ entry start
      simp [LoopEdge.iteration, guard] at part
      rename_i e
      cases e <;> exact part
    | bodyFault guard step =>
      have part := one _ entry start
      simp [LoopEdge.iteration, guard, step] at part
      rename_i e
      cases e <;> exact part
    | step guard step _ ih =>
      have part := one _ entry start
      simp [LoopEdge.iteration, guard, step] at part
      obtain ⟨_, mid, _, move, back⟩ := part
      exact (ih mid back).prepend move
end LeanGen.LLVM.Preservation
