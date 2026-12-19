import LeanGen.VerifiedCCde.Preservation.Designator

/-! A function and its arguments may be evaluated in any interleaving.
Progress and termination hold for the entire operand list. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

inductive Operands (X : Ctx) (m : Mem) : List RExpr → List Val → Prop where
  | nil : Operands X m [] []
  | cons {v r rs vs} : Settles X m (isValue v) r → Operands X m rs vs → Operands X m (r :: rs) (v :: vs)

inductive OperandMove (X : Ctx) (m : Mem) : List RExpr → List RExpr → Mem → Prop where
  | head {r t rs m'} : Move X m r t m' → OperandMove X m (r :: rs) (t :: rs) m'
  | tail {r rs ts m'} : OperandMove X m rs ts m' → OperandMove X m (r :: rs) (r :: ts) m'

variable {X : Ctx} {m m' : Mem} {rs ts : List RExpr} {vs : List Val} {r t : RExpr} {v : Val}

theorem OperandMove.focus (h : OperandMove X m rs ts m') :
    ∃ (i : Nat) (r t : RExpr), rs[i]? = some r ∧ Move X m r t m' ∧ ts = rs.set i t := by
  induction h with
  | head mv => exact ⟨0, _, _, rfl, mv, rfl⟩
  | tail _ ih =>
    obtain ⟨i, r, t, atIndex, mv, rfl⟩ := ih
    exact ⟨i + 1, r, t, atIndex, mv, rfl⟩

theorem OperandMove.ofFocus {i : Nat} (atIndex : rs[i]? = some r) (mv : Move X m r t m') :
    OperandMove X m rs (rs.set i t) m' := by
  induction rs generalizing i with
  | nil => simp at atIndex
  | cons a rest ih =>
    cases i with
    | zero => simp at atIndex; subst a; exact .head mv
    | succ i => exact .tail (ih atIndex)

theorem Settles.next {Q : RExpr → Prop} (h : Settles X m Q r) (mv : Move X m r t m') :
    m' = m ∧ Settles X m Q t := by
  cases h with
  | done _ done => exact (mv.impossible done).elim
  | step _ _ _ stable follow =>
    obtain rfl := stable _ _ mv
    exact ⟨rfl, follow _ mv⟩

theorem Operands.next (h : Operands X m rs vs) (mv : OperandMove X m rs ts m') :
    m' = m ∧ Operands X m ts vs := by
  induction mv generalizing vs with
  | head mv =>
    cases h with
    | cons left right =>
      have next := left.next mv
      exact ⟨next.1, .cons next.2 right⟩
  | tail _ ih =>
    cases h with
    | cons left right =>
      have next := ih right
      exact ⟨next.1, .cons left next.2⟩

theorem Operands.quiet (h : Operands X m rs vs) (mem : r ∈ rs) : Quiet X m r := by
  induction h with
  | nil => contradiction
  | cons first _ ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · exact first.quiet
    · exact ih rest

theorem Operands.reads (h : Operands X m rs vs) : Reads (touchedList rs) := by
  induction h with
  | nil => simp [touchedList, Reads]
  | cons head _ ih => rw [touchedList]; exact reads_append head.quiet.reads ih

def Ready (rs : List RExpr) := ∀ r ∈ rs, r.done.isSome

theorem Operands.result (h : Operands X m rs vs) (done : Ready rs) :
    ∃ fps, valsOf rs = some (vs, fps) ∧ (∀ f ∈ fps, Reads f) ∧ rmwOpenList rs = false := by
  induction h with
  | nil => exact ⟨[], rfl, by simp, rfl⟩
  | cons left right ih =>
    obtain ⟨fp, rfl⟩ := left.result (done _ (by simp))
    have read : Reads fp := by simpa [RExpr.touched] using left.quiet.reads
    obtain ⟨fps, vals, reads, rmw⟩ := ih (fun r mem => done r (List.mem_cons_of_mem _ mem))
    exact ⟨fp :: fps, by simp [valsOf, vals], by simp [read]; exact reads,
      by simp [rmwOpenList, RExpr.rmwOpen, rmw]⟩

theorem ready_of_vals {fps : List Footprint} (eq : valsOf rs = some (vs, fps)) : Ready rs := by
  induction rs generalizing vs fps with
  | nil => simp [Ready]
  | cons x xs ih =>
    cases x <;> simp [valsOf] at eq
    obtain ⟨_, _, sub, _⟩ := eq
    intro r mem
    rcases List.mem_cons.mp mem with rfl | rest
    · rfl
    · exact ih sub r rest

theorem Operands.progress (h : Operands X m rs vs) (active : ¬ Ready rs) :
    ∃ ts, OperandMove X m rs ts m := by
  induction h with
  | nil => exact (active (by simp [Ready])).elim
  | cons left _ ih =>
    cases left with
    | step _ _ prog =>
      obtain ⟨_, mv⟩ := prog
      exact ⟨_, .head mv⟩
    | done _ done =>
      obtain ⟨_, mv⟩ := ih (fun rest => active (by
        intro r mem
        rcases List.mem_cons.mp mem with rfl | sub
        · exact done
        · exact rest r sub))
      exact ⟨_, .tail mv⟩

abbrev Earlier (X : Ctx) (m : Mem) (ts rs : List RExpr) := OperandMove X m rs ts m

private theorem acc_cons {P : RExpr → Prop} (h : Settles X m P r) (acc : Acc (Earlier X m) rs) :
    Acc (Earlier X m) (r :: rs) := by
  induction h generalizing rs with
  | done q done post =>
    induction acc with
    | intro rs _ ih =>
      constructor
      intro ts mv
      cases mv with
      | head mv => exact (mv.impossible done).elim
      | tail mv => exact ih _ mv
  | step q active prog stable next left =>
    induction acc with
    | intro rs sub ih =>
      constructor
      intro ts mv
      cases mv with
      | head mv => exact left _ mv (.intro _ sub)
      | tail mv => exact ih _ mv

theorem Operands.terminates (h : Operands X m rs vs) : Acc (Earlier X m) rs := by
  induction h with
  | nil => exact .intro _ (by intro _ mv; cases mv)
  | cons left _ ih => exact acc_cons left ih

end LeanGen.VerifiedCCde.Preservation
