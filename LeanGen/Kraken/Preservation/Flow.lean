import LeanGen.Kraken.Preservation.Entry

/-! Termination, bounds failures, and nontermination of emitted code are
three different observations. A stuck instruction satisfies none of them.
The runner adds three external calls to Kraken's instruction semantics. -/

set_option autoImplicit false
namespace LeanGen.AArch64
open Kraken (WellFormedLayout)
open Semantics (Fault)
namespace Preservation

/-- The standard external operations interpreted by the Lean runner. -/
inductive NumericHelper where
  | cast | f32 | f64

def NumericHelper.symbol : NumericHelper → String
  | .cast => "lean_gen_cast"
  | .f32 => "lean_gen_f32"
  | .f64 => "lean_gen_f64"

def NumericHelper.eval : NumericHelper → UInt64 → UInt64 → UInt64 → UInt64
  | .cast => Runtime.cast
  | .f32 => Runtime.f32
  | .f64 => Runtime.f64

/-- At a helper entry the argument words are in X0 through X2. The only
data change is the result in X0. The return address is already in X30. -/
def NumericHelper.resume (op : NumericHelper) (d : MachineData) : MachineState :=
  let r := d.regs
  ⟨{ d with regs := { r with X0 := op.eval r.X0 r.X1 r.X2 } }, r.X30.toInt64⟩

/-- An external entry must be non-executable for every register and
memory state. A label on a real instruction cannot override that instruction. -/
def NumericHelper.Guarded (op : NumericHelper) (e : Executable) : Prop :=
  ∀ ⦃s : MachineState⦄ ⦃P : MachineState → Prop⦄, step1 e s P →
    e.labels.label? op.symbol ≠ some s.pc

def ExternalStep (e : Executable) (s : MachineState) (P : MachineState → Prop) : Prop :=
  ∃ op : NumericHelper, op.Guarded e ∧ e.labels.label? op.symbol = some s.pc ∧ P (op.resume s.data)

/-- A pure word-ABI extension can return a scalar in X0. It has no access to
memory and cannot replace an executable instruction or a standard helper. -/
structure ScalarHelper where
  symbol : String
  eval : Reg64s → UInt64

def ScalarHelper.resume (op : ScalarHelper) (d : MachineData) : MachineState :=
  ⟨{ d with regs := { d.regs with X0 := op.eval d.regs } }, d.regs.X30.toInt64⟩

def ScalarHelper.Guarded (op : ScalarHelper) (e : Executable) : Prop :=
  (∀ ⦃s : MachineState⦄ ⦃P : MachineState → Prop⦄, step1 e s P →
    e.labels.label? op.symbol ≠ some s.pc) ∧
  ∀ h : NumericHelper, e.labels.label? op.symbol ≠ e.labels.label? h.symbol

/-- Linked code uses Kraken's step relation directly. The runner also
interprets numeric helper entries, reserved as non-executable words. -/
inductive Mode where
  | linked | runner
  | extended (op : ScalarHelper)

def Mode.step : Mode → Executable → MachineState → (MachineState → Prop) → Prop
  | .linked => step1
  | .runner => fun e s P => step1 e s P ∨ ExternalStep e s P
  | .extended op => fun e s P => (step1 e s P ∨ ExternalStep e s P) ∨
      (op.Guarded e ∧ e.labels.label? op.symbol = some s.pc ∧ P (op.resume s.data))

/-- A linked program. Code addresses come from the supplied placement. -/
structure Image where
  program : Program
  layout : WellFormedLayout program
  mode : Mode := .linked

attribute [instance] Image.layout

abbrev Image.step (m : Image) := m.mode.step m.program.toExecutable
abbrev Image.pc (m : Image) (k : Nat) := m.program.toExecutable.addrOf k
abbrev Image.atPC (m : Image) (k : Nat) (s : MachineData) : MachineState := ⟨s, m.pc k⟩

def Image.aborts (m : Image) (t : MachineState) : Prop :=
  m.program.toExecutable.labels.label? "abort" = some t.pc

-- Universal execution, even for an instruction with nondeterministic effects.
def Steps (m : Image) : Nat → MachineState → Prop
  | 0, _ => True
  | n+1, s => ∃ q, m.step s q ∧ ∀ t, q t → Steps m n t

variable {m : Image} {s : MachineState} {P Q : MachineState → Prop} {α β : Type}

theorem Image.ordinary (m : Image) (st : step1 m.program.toExecutable s P) :
    m.step s P := by
  unfold step
  cases m.mode
  · exact st
  · exact Or.inl st
  · exact Or.inl (Or.inl st)

/-- An instruction-only segment is valid in either calling environment. -/
theorem Image.lift (m : Image) (run : Eventually (step1 m.program.toExecutable) P s) :
    Eventually m.step P s := by
  induction run with
  | done _ hit => exact .done _ hit
  | step t q st _ ih => exact .step t q (m.ordinary st) ih

theorem Image.prefix (m : Image)
    (run : Eventually (step1 m.program.toExecutable) (Eventually m.step P) s) :
    Eventually m.step P s :=
  eventually_trans _ _ _ _ (m.lift run) fun _ => id

theorem Steps.weaken {n : Nat} (h : Steps m (n+1) s) : Steps m n s := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih =>
    obtain ⟨q, step, next⟩ := h
    exact ⟨q, step, fun t ht => ih (next t ht)⟩

theorem Steps.prepend {n : Nat} (h : Eventually m.step P s)
    (next : ∀ t, P t → Steps m n t) : Steps m n s := by
  induction h with
  | done _ hit => exact next _ hit
  | step t q step _ ih => exact Steps.weaken ⟨q, step, ih⟩

private theorem effect_reaches {e : Effects} (h : e.All P) : ∃ t, P t := by
  induction e with
  | done t => exact ⟨t, h⟩
  | undefined k ih => exact ih _ (h (Kraken.NondetSupportingType.from_hash 0))
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
    exact ih () h
  | _ => exact False.elim h

private theorem step_reaches (st : m.step s P) : ∃ t, P t := by
  unfold Image.step at st
  generalize m.mode = mode at st
  cases mode with
  | linked => exact effect_reaches st
  | runner =>
    rcases st with ordinary | ⟨op, _, _, hit⟩
    · exact effect_reaches ordinary
    · exact ⟨_, hit⟩
  | extended op =>
    rcases st with (ordinary | ⟨_, _, _, hit⟩) | ⟨_, _, hit⟩
    · exact effect_reaches ordinary
    · exact ⟨_, hit⟩
    · exact ⟨_, hit⟩

theorem reached (h : Eventually m.step P s) : ∃ t, P t := by
  induction h with
  | done t ht => exact ⟨t, ht⟩
  | step _ q step _ ih =>
    obtain ⟨t, ht⟩ := step_reaches step
    exact ih t ht

/-- Divergence requires arbitrarily many machine or external steps. Labels
have zero size, so traversing labels alone can never establish divergence. -/
def Observes (m : Image) (src : Except Fault α) (post : α → MachineState → Prop)
    (s : MachineState) : Prop :=
  match src with
  | .ok x => Eventually m.step (post x) s
  | .error .outOfBounds => Eventually m.step m.aborts s
  | .error .diverged => ∀ n, Steps m n s
  | .error .timeout | .error (.invalidProcedure _) => False

namespace Observes
variable {src : Except Fault α} {post : α → MachineState → Prop}

theorem before (h : Eventually m.step P s) (k : ∀ t, P t → Observes m src post t) :
    Observes m src post s := by
  cases src with
  | ok x => exact eventually_trans _ _ _ _ h k
  | error e => cases e with
    | outOfBounds => exact eventually_trans _ _ _ _ h k
    | diverged => exact fun n => Steps.prepend h (fun t ht => k t ht n)
    | _ =>
      obtain ⟨t, ht⟩ := reached h
      exact False.elim (k t ht)

theorem bind {f : α → Except Fault β} {next : β → MachineState → Prop}
    (h : Observes m src post s) (k : ∀ x t, post x t → Observes m (f x) next t) :
    Observes m (src >>= f) next s := by
  cases src with
  | ok x => exact before h (k x)
  | error e => cases e <;> exact h

theorem weaken {q : α → MachineState → Prop} (h : Observes m src post s)
    (k : ∀ x t, post x t → q x t) : Observes m src q s := by
  cases src with
  | ok x => exact eventually_weaken _ _ _ _ (k x) h
  | error e => cases e <;> exact h

theorem pure {x : α} (h : post x s) : Observes m (.ok x) post s := .done _ h

end Observes

variable {σ : Type}

/-- Simulation of unbounded loops. The back edge must take an instruction
step, which supplies the progress needed for the nonterminating case. -/
theorem while_correct (test : Semantics.Exp σ .bool) (body : Semantics.Stm σ .unit)
    (head enter back exit : σ → MachineState → Prop)
    (guard : ∀ x t, head x t → Observes m (test x) (fun b => if b then enter x else exit x) t)
    (run : ∀ x t, enter x t → Observes m (body x) (fun y => back y.2) t)
    (branch : ∀ x t, back x t → m.step t (head x))
    (x : σ) (t : MachineState) (start : head x t) :
    Observes m (Semantics.whileLoop test body x) (fun y => exit y.2) t := by
  by_cases div : Semantics.whileLoop test body x = .error .diverged
  · rw [div]
    intro n
    induction n generalizing x t with
    | zero => trivial
    | succ n ih =>
      rw [Semantics.whileLoop.eq_1] at div
      have g := guard x t start
      cases ht : test x with
      | error f =>
        rw [ht] at g div
        cases div
        exact g (n+1)
      | ok b =>
        cases b
        · rw [ht] at div
          cases div
        rw [ht] at g div
        refine Steps.prepend (P := enter x) g ?_
        intro u hu
        have r := run x u hu
        cases hb : body x with
        | error f =>
          rw [hb] at r div
          cases div
          exact r (n+1)
        | ok v =>
          obtain ⟨_, y⟩ := v
          rw [hb] at r div
          apply Steps.prepend (P := back y) r
          exact fun u hu => ⟨head y, branch y u hu, fun q hq => ih y q hq div⟩
  generalize eq : Semantics.whileLoop test body x = result at *
  have trace := Semantics.whileLoop_trace eq div
  clear eq div
  induction trace generalizing t with
  | stop h =>
    have g := guard _ t start
    rw [h] at g
    exact g
  | testFault h =>
    have g := guard _ t start
    rw [h] at g
    rename_i _ f
    cases f <;> exact g
  | @bodyFault x f ht hb =>
    have g := guard _ t start
    rw [ht] at g
    refine Observes.before (P := enter x) g ?_
    intro u hu
    have r := run _ _ hu
    rw [hb] at r
    cases f <;> exact r
  | @step x y _ ht hb _ ih =>
    have g := guard _ t start
    rw [ht] at g
    refine Observes.before (P := enter x) g ?_
    intro u hu
    have r := run _ _ hu
    rw [hb] at r
    refine Observes.before (P := back y) r ?_
    intro v hv
    have j : Eventually m.step (head y) v :=
      .step v _ (branch _ v hv) (fun q hq => .done q hq)
    exact Observes.before j ih

/-- Counted loops use the upper bound fixed at entry, even if a body
changes the variables used to compute that bound. -/
theorem counted_correct (body : Nat → σ → Except Fault (Unit × σ)) (limit : Nat)
    (head exit : Nat → σ → MachineState → Prop)
    (stop : ∀ i x t, limit ≤ i → head i x t → Eventually m.step (exit i x) t)
    (run : ∀ i x t, i < limit → head i x t →
        Observes m (body i x) (fun y => head (i + 1) y.2) t)
    (i : Nat) (x : σ) (t : MachineState) (start : head i x t) :
    Observes m (Semantics.loop body i (limit - i) x) (fun y => exit (max limit i) y.2) t := by
  generalize h : limit - i = count
  induction count generalizing i x t with
  | zero =>
    have le : limit ≤ i := by omega
    rw [Nat.max_eq_right le]
    exact stop _ _ _ le start
  | succ n ih =>
    have lt : i < limit := by omega
    rw [Semantics.loop]
    apply Observes.bind (run i x t lt start)
    rintro ⟨_, y⟩ u hu
    rw [Nat.max_eq_left (Nat.le_of_lt lt)]
    simpa only [Nat.max_eq_left lt] using ih (i + 1) y u hu (by omega)

end Preservation
end LeanGen.AArch64
