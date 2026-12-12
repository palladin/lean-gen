import LeanGenX64.Execute
import LeanGenX64.LayoutPreservation

/-! Relate the runner's concrete execution to Kraken's universal instruction
steps and the external steps at the three reserved numeric entries.
Control returns to the caller at a return or a failed bounds check. -/

set_option autoImplicit false
namespace LeanGen.X64
open Preservation (Image NumericHelper)

variable {s : MachineState} {P : MachineState → Prop} {p : Program}

private theorem run_effect {e : Effects} (all : e.All P) (seed : UInt64) :
    ∃ t, e.run seed = .ok t ∧ P t := by
  induction e with
  | done t => exact ⟨t, rfl, all⟩
  | undefined k ih => exact ih _ (all (Kraken.NondetSupportingType.from_hash seed))
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
    exact ih () all
  | _ => exact False.elim all

namespace CodeLayout.Checked

/-- Cache the same control addresses as `executeProgram` on a checked image. -/
def driver (h : CodeLayout.Checked p) : Runner :=
  Runner.make h.runnerImage.program.toExecutable p.length

variable (h : CodeLayout.Checked p)

private theorem abort_ne_stop (hit : h.runnerImage.aborts s) : s.pc ≠ h.driver.stop := by
  unfold Image.aborts at hit
  rw [h.boundary (i := 0) rfl] at hit
  rw [← Option.some.inj hit]
  exact h.distinct (i := 1) (j := 2) rfl (by decide)

private theorem stop_eq : h.driver.stop = h.addr 3 := by
  have lab : boundaries[2]? = some (.label ".L_stop") := rfl
  have atStop : h.runnerImage.program.toExecutable.labels.label? ".L_stop" = some (h.addr 2) :=
    Image.resolve ((h.suffix 2).trans lab)
  exact Option.some.inj (atStop.symm.trans (h.boundary lab))

private theorem ordinary (st : step1 h.runnerImage.program.toExecutable s P) :
    s.pc ≠ h.driver.stop ∧ h.driver.abort ≠ some s.pc ∧
    ∃ t, P t ∧ h.driver.next s = .ok t := by
  have cast : h.driver.cast ≠ some s.pc := NumericHelper.cast.guarded h st
  have single : h.driver.f32 ≠ some s.pc := NumericHelper.f32.guarded h st
  have double : h.driver.f64 ≠ some s.pc := NumericHelper.f64.guarded h st
  obtain ⟨t, run, hit⟩ := run_effect st (hash s.data.regs)
  refine ⟨by rw [h.stop_eq]; exact h.blocked (i := 3) rfl st, h.inactive (i := 0) rfl rfl st, t, hit, ?_⟩
  simp only [Runner.next, ite_eq_right cast, ite_eq_right single, ite_eq_right double]
  exact run

/-- Check the runner's ordered dispatch against the resolved symbol.
The disjoint addresses exclude both earlier helpers and terminal states. -/
theorem dispatch (op : NumericHelper)
    (entry : h.runnerImage.program.toExecutable.labels.label? op.symbol = some s.pc)
    (align : s.data.regs.rsp.toBitVec.toNat % 16 = 8) :
    s.pc ≠ h.driver.stop ∧ h.driver.abort ≠ some s.pc ∧
    h.driver.next s = (helperReturn h.driver.exe s op.eval).run (hash s.data.regs) := by
  have atEntry : s.pc = h.addr (op.index+1) :=
    Option.some.inj (entry.symm.trans (h.boundary op.label))
  have earlier {i : Nat} {name : String} (label : boundaries[i]? = some (.label name))
      (word : boundaries[i+1]? = some boundaryWord) (lt : i+1 < op.index+1) :
      h.runnerImage.program.toExecutable.labels.label? name ≠ some s.pc := by
    rw [h.boundary label, atEntry, ne_eq, Option.some.injEq]
    exact h.distinct word lt
  refine ⟨?_, earlier (i := 0) rfl rfl (by cases op <;> decide), ?_⟩
  · rw [atEntry, h.stop_eq]
    exact (h.distinct (i := 3) (j := op.index+1) rfl (by cases op <;> decide)).symm
  cases op with
  | cast =>
    change h.driver.cast = some s.pc at entry
    rw [Runner.next, ite_eq_left entry]
    exact ite_eq_left align
  | f32 =>
    have skip : h.driver.cast ≠ some s.pc :=
      earlier NumericHelper.cast.label NumericHelper.cast.word (by decide)
    change h.driver.f32 = some s.pc at entry
    rw [Runner.next, ite_eq_right skip, ite_eq_left entry]
    exact ite_eq_left align
  | f64 =>
    have skip : h.driver.cast ≠ some s.pc :=
      earlier NumericHelper.cast.label NumericHelper.cast.word (by decide)
    have skip32 : h.driver.f32 ≠ some s.pc :=
      earlier NumericHelper.f32.label NumericHelper.f32.word (by decide)
    change h.driver.f64 = some s.pc at entry
    rw [Runner.next, ite_eq_right skip, ite_eq_right skip32, ite_eq_left entry]
    exact ite_eq_left align

/-- Each instruction or external step consumes one fuel unit. The runner's
choice satisfies the postcondition even for undefined bits. -/
theorem step (st : h.runnerImage.step s P) :
    ∃ t, P t ∧ h.driver.run s 0 = .error "out of fuel" ∧
      ∀ n, h.driver.run s (n+1) = h.driver.run t n := by
  obtain ⟨active, live, t, hit, next⟩ : s.pc ≠ h.driver.stop ∧ h.driver.abort ≠ some s.pc ∧
      ∃ t, P t ∧ h.driver.next s = .ok t := by
    rcases st with ordinary | ⟨op, _, entry, align, hit⟩
    · exact h.ordinary ordinary
    · obtain ⟨active, live, next⟩ := h.dispatch op entry align
      obtain ⟨t,run,ok⟩ := run_effect hit (hash s.data.regs)
      exact ⟨active, live, t, ok, next.trans run⟩
  refine ⟨t, hit, ?_, ?_⟩
  · rw [Runner.run, ite_eq_right active, ite_eq_right live]
  · intro n
    rw [Runner.run, ite_eq_right active, ite_eq_right live]
    simp only [next]

end CodeLayout.Checked

/-- A sharp fuel threshold. Smaller budgets time out and every budget at
least as large produces exactly the same outcome, including all of memory. -/
def Finishes (run : Nat → Except String MachineData) (result : Except String MachineData) : Prop :=
  ∃ cost : Nat, ∀ fuel, run fuel = if cost ≤ fuel then result else .error "out of fuel"

/-- Observable results of the concrete runner, for every fuel budget. -/
def ExecutionAgrees {α : Type} (run : Nat → Except String MachineData)
    (source : Except Semantics.Fault α) (post : α → MachineData → Prop) : Prop :=
  match source with
  | .ok x => ∃ d, post x d ∧ Finishes run (.ok d)
  | .error .outOfBounds => Finishes run (.error "aborted")
  | .error .diverged => ∀ fuel, run fuel = .error "out of fuel"
  | .error .timeout | .error (.invalidProcedure _) => False

namespace CodeLayout.Checked
variable (h : CodeLayout.Checked p)

private theorem finite (ev : Eventually h.runnerImage.step P s)
    (out : MachineState → Except String MachineData)
    (terminal : ∀ t, P t → ∀ fuel, h.driver.run t fuel = out t) :
    ∃ t, P t ∧ Finishes (h.driver.run s) (out t) := by
  induction ev with
  | done t hit =>
    exact ⟨t, hit, 0, fun fuel => by rw [ite_eq_left (Nat.zero_le _)]; exact terminal t hit fuel⟩
  | step t q st _ ih =>
    obtain ⟨u, hu, empty, advance⟩ := h.step st
    obtain ⟨v, hv, cost, result⟩ := ih u hu
    refine ⟨v, hv, cost+1, ?_⟩
    intro fuel
    cases fuel with
    | zero => exact empty
    | succ n => simp only [advance, result, Nat.succ_le_succ_iff]

private theorem exhaust (fuel : Nat) (many : Preservation.Steps h.runnerImage (fuel+1) s) :
    h.driver.run s fuel = .error "out of fuel" := by
  induction fuel generalizing s with
  | zero =>
    obtain ⟨_, st, _⟩ := many
    obtain ⟨_, _, empty, _⟩ := h.step st
    exact empty
  | succ n ih =>
    obtain ⟨_, st, more⟩ := many
    obtain ⟨u, hu, _, advance⟩ := h.step st
    rw [advance]
    exact ih (more u hu)

/-- Follow the runner's chosen path through a universal Kraken proof. -/
theorem executes {α : Type} {src : Except Semantics.Fault α} {post : α → MachineData → Prop}
    (seen : Preservation.Observes h.runnerImage src
      (fun x t => t.pc = h.driver.stop ∧ post x t.data) s) :
    ExecutionAgrees (h.driver.run s) src post := by
  cases src with
  | ok x =>
    obtain ⟨t, ⟨_, hit⟩, spec⟩ := h.finite seen (fun t => .ok t.data)
      (fun t ht _ => by rw [Runner.run.eq_def, ite_eq_left ht.1])
    exact ⟨t.data, hit, spec⟩
  | error err =>
    cases err with
    | outOfBounds =>
      obtain ⟨_, _, spec⟩ := h.finite seen (fun _ => .error "aborted") (by
        intro t hit n
        have halt : h.driver.abort = some t.pc := hit
        rw [Runner.run.eq_def, ite_eq_right (h.abort_ne_stop hit), ite_eq_left halt])
      exact spec
    | diverged => exact fun n => h.exhaust n (seen (n+1))
    | _ => exact seen

end CodeLayout.Checked

/-- The runner starts at the exported label, with the caller's return address
already on the stack. Its result agrees with the proof for every fuel budget. -/
theorem executeProgram_correct {entry : String} {i : Nat} {data : MachineData}
    {α : Type} {src : Except Semantics.Fault α} {post : α → MachineData → Prop}
    (h : CodeLayout.Checked p)
    (label : h.runnerImage.program[i]? = some (.label entry))
    (seen : Preservation.Observes h.runnerImage src
      (fun x t => t.pc = h.driver.stop ∧ post x t.data) (h.runnerImage.atPC i data)) :
    ExecutionAgrees (executeProgram p entry data) src post := by
  have runner : executeProgram p entry data = h.driver.run (h.runnerImage.atPC i data) := by
    funext fuel
    unfold executeProgram
    have atEntry : h.runnerImage.program.toExecutable.labels.label? entry =
        some (h.runnerImage.pc i) := Image.resolve label
    rw [h.runner_eq]
    dsimp only [Runner.execute, Runner.make]
    rw [atEntry]
    rfl
  rw [runner]
  exact h.executes seen

end LeanGen.X64
