import LeanGen.LLVM.Eval

/-! Induction at a counted loop's header in the executable IR semantics. -/

set_option autoImplicit false

namespace LeanGen.LLVM.Eval

/-- A header invariant, one IR iteration, and the exit path suffice to verify an array fold.
The invariant describes the live registers and memory. Each iteration may choose a new frame
and memory satisfying the invariant. The conclusion includes the final observable memory. -/
theorem run_counted_fold {α β : Type} (xs : List α) (update : β → α → β)
    {w : SizeWidth} {p : Program} {stack : List (Lean.IR.VarId × Frame)}
    (header : Nat → β → Frame → Memory → Prop) (result : β → Value × Memory)
    (iterationSteps exitSteps : Nat)
    (iterate : ∀ i (hi : i < xs.length) a frame mem, header i a frame mem →
      ∃ next mem', header (i + 1) (update a xs[i]) next mem' ∧
        ∀ fuel, run w p (fuel + iterationSteps) frame stack mem = run w p fuel next stack mem')
    (finish : ∀ a frame mem, header xs.length a frame mem →
      ∀ fuel, run w p (fuel + exitSteps) frame stack mem = .ok (result a))
    (initial : β) (frame : Frame) (mem : Memory) (start : header 0 initial frame mem)
    (spare : Nat) :
    run w p (spare + exitSteps + xs.length * iterationSteps) frame stack mem =
      .ok (result (xs.foldl update initial)) := by
  suffices ∀ (rest : List α) (i : Nat) (a : β) (f : Frame) (m : Memory),
      i ≤ xs.length → xs.drop i = rest → header i a f m →
      run w p (spare + exitSteps + rest.length * iterationSteps) f stack m =
        .ok (result (rest.foldl update a)) from
    this xs 0 initial frame mem (Nat.zero_le _) (List.drop_zero ..) start
  intro rest
  induction rest with
  | nil =>
    intro i a f m bound suffix inv
    have len := congrArg List.length suffix
    simp only [List.length_drop, List.length_nil] at len
    have : i = xs.length := by omega
    subst i
    simpa using finish a f m inv spare
  | cons x tail ih =>
    intro i a f m bound suffix inv
    have len := congrArg List.length suffix
    simp only [List.length_drop, List.length_cons] at len
    have hi : i < xs.length := by omega
    rw [List.drop_eq_getElem_cons hi] at suffix
    obtain ⟨rfl, remaining⟩ := List.cons.inj suffix
    obtain ⟨next, mem', invariant, step⟩ := iterate i hi a f m inv
    rw [List.length_cons, Nat.succ_mul, ← Nat.add_assoc, step]
    exact ih (i + 1) _ next mem' hi remaining invariant

end LeanGen.LLVM.Eval
