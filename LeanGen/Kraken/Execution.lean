import LeanGen.Kraken.Execute
import LeanGen.Kraken.LayoutPreservation

/-! From Kraken's universal step to the step chosen by the concrete runner.
Non-executable boundary words prevent a formal trace from passing silently
through a return, a bounds failure or an external routine. -/

set_option autoImplicit false
namespace LeanGen.AArch64
open Preservation (Image)

variable {m : Image} {k : Nat} {s : MachineState} {P : MachineState → Prop}
    {p : Program} {name : String}

private theorem run_effect {e : Effects} (all : e.All P) (seed : UInt64) :
    ∃ t, e.run seed = .ok t ∧ P t := by
  induction e with
  | done t => exact ⟨t, rfl, all⟩
  | undefined k ih => exact ih _ (all (Kraken.NondetSupportingType.from_hash seed))
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
    exact ih () all
  | _ => exact False.elim all

private theorem next_pc {d : Directive} (atIndex : m.program[k]? = some d) :
    m.pc (k+1) = m.pc k + .ofNat (m.layout.size k) := by
  have item : m.program.toExecutable.program[k]? = some
      { directive := d, size := m.layout.size k } := by
    simp [Kraken.Layout.apply_getElem?, atIndex]
  exact m.program.toExecutable.addrOf_succ item

private theorem cannot_step (atIndex : m.program[k]? = some boundaryWord)
    (step : m.step s P) : s.pc ≠ m.pc k := by
  rintro pc
  have size : m.layout.size k = 4 := by rw [Kraken.Layout.size, atIndex]; rfl
  letI := m.program.toExecutable.labels
  unfold Image.step step1 Executable.step at step
  dsimp only at step
  rw [pc, Directives.interp_directivesAtAddress_of_zeroSizePrefix
    (Kraken.Program.directivesAtAddress_addrOf m.program atIndex (by omega))] at step
  simp only [Directives.interp, boundaryWord, Directive.interp, Kraken.Effects.All] at step

private theorem label_pc (label : m.program[k]? = some (.label name)) :
    m.pc (k+1) = m.pc k := by
  have size : m.layout.size k = 0 := by rw [Kraken.Layout.size, label]
  rw [next_pc label, size, show Int64.ofNat 0 = 0 from rfl, Int64.add_zero]

private theorem cannot_enter (label : m.program[k]? = some (.label name))
    (guarded : m.program[k+1]? = some boundaryWord) (step : m.step s P) :
    m.program.toExecutable.labels.label? name ≠ some s.pc := by
  rw [Image.resolve label, ← label_pc label]
  exact fun eq => cannot_step guarded step (Option.some.inj eq.symm)

namespace CodeLayout.Checked

/-- Cache the same control addresses as `Module.execute` on a checked image. -/
def driver (h : CodeLayout.Checked p) : Runner :=
  Runner.make h.runnerImage.program.toExecutable p.length

variable (h : CodeLayout.Checked p)

private theorem suffix (i : Nat) :
    h.runnerImage.program[p.length+i]? = runtimeStubs[i]? := by
  change (p ++ runtimeStubs)[p.length+i]? = _
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

private theorem stop_word : h.runnerImage.program[p.length+2]? = some boundaryWord :=
  h.suffix 2

private theorem abort_ne_stop (hit : h.runnerImage.aborts s) : s.pc ≠ h.driver.stop := by
  have label : h.runnerImage.program[p.length]? = some (.label "abort") := h.suffix 0
  have guard : h.runnerImage.program[p.length+1]? = some boundaryWord := h.suffix 1
  have size : h.runnerImage.layout.size (p.length+1) = 4 := by
    rw [Kraken.Layout.size, guard]; rfl
  unfold Image.aborts at hit
  rw [Image.resolve label] at hit
  change s.pc ≠ h.runnerImage.pc (p.length+1+1)
  rw [← Option.some.inj hit, next_pc guard, size, label_pc label, ne_comm, ne_eq, Int64.add_eq_left]
  decide

/-- Every genuine step in a successful proof consumes one fuel unit.
The chosen state satisfies the postcondition even for undefined bits. -/
theorem step (st : h.runnerImage.step s P) :
    ∃ t, P t ∧ h.driver.run s 0 = .error "out of fuel" ∧
      ∀ n, h.driver.run s (n+1) = h.driver.run t n := by
  have active : s.pc ≠ h.driver.stop := cannot_step h.stop_word st
  have ordinary {i : Nat} {l : String} (label : runtimeStubs[i]? = some (.label l))
      (guarded : runtimeStubs[i+1]? = some boundaryWord) :
      h.runnerImage.program.toExecutable.labels.label? l ≠ some s.pc :=
    cannot_enter ((h.suffix i).trans label) ((h.suffix (i+1)).trans guarded) st
  have live : h.driver.abort ≠ some s.pc := ordinary (i := 0) rfl rfl
  have cast : h.driver.cast ≠ some s.pc := ordinary (i := 3) rfl rfl
  have single : h.driver.f32 ≠ some s.pc := ordinary (i := 5) rfl rfl
  have double : h.driver.f64 ≠ some s.pc := ordinary (i := 7) rfl rfl
  obtain ⟨t, run, hit⟩ := run_effect st (hash s.data.regs)
  have next : h.driver.next s = .ok t := by
    simp only [Runner.next, ite_eq_right cast, ite_eq_right single, ite_eq_right double]
    exact run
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

/-- A formal execution of an exported entry determines the result of the
actual checked runner for every fuel budget. The caller supplies the input
data and the runner installs the return address in X30. -/
theorem Module.execute_correct {fs : Module} {entry : String} {i : Nat} {data : MachineData}
    {α : Type} {src : Except Semantics.Fault α} {post : α → MachineData → Prop}
    (checked : fs.check = .ok ()) (exported : fs.any (·.name == entry) = true)
    (label : (Module.checked_layout checked).runnerImage.program[i]? = some (.label entry))
    (seen : let h := Module.checked_layout checked
      Preservation.Observes h.runnerImage src (fun x t => t.pc = h.driver.stop ∧ post x t.data)
        (h.runnerImage.atPC i (Runner.enter data h.driver.stop))) :
    ExecutionAgrees (fs.execute entry data) src post := by
  have h := Module.checked_layout checked
  have runner : fs.execute entry data = h.driver.run
      (h.runnerImage.atPC i (Runner.enter data h.driver.stop)) := by
    funext fuel
    unfold Module.execute
    have atEntry : h.runnerImage.program.toExecutable.labels.label? entry =
        some (h.runnerImage.pc i) := Image.resolve label
    simp only [checked, exported, bind, Except.bind, ite_true]
    rw [h.runner_eq, atEntry]
    rfl
  rw [runner]
  exact h.executes seen

end LeanGen.AArch64
