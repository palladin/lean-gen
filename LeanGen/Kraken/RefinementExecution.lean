import LeanGen.Kraken.Refinement
import LeanGen.Kraken.ExecutePreservation

/-! Transport machine refinement to the checked, fuel-bounded runner.
An optimized loop can reach its return address in fewer steps. -/

set_option autoImplicit false

namespace LeanGen.AArch64
open Kraken (WellFormedLayout)
open Kraken.AArch64.AAPCS64

variable {fs fast : Module} {name other : String} {d : MachineData}
    {xs : Array UInt64} {rest : DataMem} {bytes optBytes : Nat}

/-- A self-contained procedure whose entry labels the first directive. -/
structure Standalone (fs : Module) (name : String) : Prop where
  checked : fs.check = .ok ()
  exported : fs.any (·.name == name) = true
  entry : fs.program[0]? = some (.label name)
  bound : fs.program.usedLabels ⊆ Kraken.Program.labels fs.program

/-- Run a proof of a stand-alone entry in the larger image used by the runner. -/
private theorem Standalone.finish (valid : Standalone fs name)
    (Q : UInt64 → Prop) (len : d.regs.X0 = xs.size.toUInt64)
    (ready : Runner.Ready bytes (inputWords xs d.regs.X1 rest) d)
    (run : ∀ [WellFormedLayout fs.program] (ra : Int64) (t : MachineData),
      arrayCall xs d.regs.X1 rest bytes ra t →
      Eventually (step1 fs.program.toExecutable)
        (fun s => s.pc = ra ∧ Ret bytes (inputWords xs d.regs.X1 rest) ra t s.data ∧
          Q s.data.regs.X0) ⟨t, fs.program.toExecutable.addrOf 0⟩) :
    ∃ final, Finishes (fs.execute name d) (.ok final) ∧
      Runner.Restores bytes (inputWords xs d.regs.X1 rest) d final ∧ Q final.regs.X0 := by
  let h := Module.checked_layout valid.checked
  let ra := h.driver.stop
  letI : WellFormedLayout (fs.program ++ runtimeStubs) := h.runnerImage.layout
  letI : WellFormedLayout fs.program := Kraken.WellFormedLayout.take (p₂ := runtimeStubs) fs.program
  have start := run ra (Runner.enter d ra) ⟨len, rfl, ready.enter ra⟩
  have full := Eventually.append_left fs.program runtimeStubs valid.bound _ _ start
  have label : h.runnerImage.program[0]? = some (.label name) := by
    change (fs.program ++ runtimeStubs)[0]? = _
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp valid.entry).choose]
    exact valid.entry
  have outcome : ExecutionAgrees (fs.execute name d) (.ok ())
      (fun _ s => Runner.Restores bytes (inputWords xs d.regs.X1 rest) d s ∧ Q s.regs.X0) := by
    apply Module.execute_correct valid.checked valid.exported label
    exact h.runnerImage.lift full
  obtain ⟨final, ok, done⟩ := outcome
  exact ⟨final, done, ok⟩

theorem Finishes.unique {run : Nat → Except String MachineData}
    {a b : Except String MachineData} (x : Finishes run a) (y : Finishes run b) : a = b := by
  obtain ⟨i, hi⟩ := x
  obtain ⟨j, hj⟩ := y
  have eq := (hi (max i j)).symm.trans (hj (max i j))
  rwa [ite_eq_left (Nat.le_max_left ..), ite_eq_left (Nat.le_max_right ..)] at eq

/-- The runners have separate fuel thresholds. Only their returned word
and the calling convention are observable. -/
theorem ArrayRefinement.execute (rel : ArrayRefinement fs.program fast.program bytes optBytes)
    (ref : Standalone fs name) (opt : Standalone fast other)
    (fits : xs.size * 8 ≤ 2 ^ 64) (len : d.regs.X0 = xs.size.toUInt64)
    (ready : Runner.Ready bytes (inputWords xs d.regs.X1 rest) d)
    {e : MachineData} {mem : DataMem} (length : e.regs.X0 = xs.size.toUInt64)
    (ready' : Runner.Ready optBytes (inputWords xs e.regs.X1 mem) e) :
    ∃ r s, Finishes (fs.execute name d) (.ok r) ∧ Finishes (fast.execute other e) (.ok s) ∧
      Runner.Restores bytes (inputWords xs d.regs.X1 rest) d r ∧
      Runner.Restores optBytes (inputWords xs e.regs.X1 mem) e s ∧ r.regs.X0 = s.regs.X0 := by
  obtain ⟨r, ran, saved, returns⟩ :=
    ref.finish (ArrayReturns fast.program optBytes xs) len ready
      (by intro layout ra t call; exact rel xs _ _ ra t fits call)
  obtain ⟨s, ran', saved', eq⟩ :=
    opt.finish (fun v => v = r.regs.X0) length ready' (by
      intro layout ra t call
      exact eventually_weaken _ _ _ _ (fun _ h => ⟨h.1, h.2.2, h.2.1⟩)
        (returns _ _ ra t call))
  exact ⟨r, s, ran, ran', saved, saved', eq.symm⟩

open Std.ExtHashMap
open Preservation (actuals caller Passed packed)

/-- A smaller private stack reservation leaves the extra bytes with the caller. -/
private theorem smaller {n : Nat} (le : n ≤ bytes) (fit : bytes ≤ 2 ^ 64)
    (ready : Runner.Ready bytes (inputWords xs d.regs.X1 rest) d) :
    ∃ tail, Runner.Ready n (inputWords xs d.regs.X1 tail) d := by
  obtain ⟨aligned, h⟩ := ready
  rw [Preservation.reserve_split le fit, inputWords, sep_comm_l (Kraken.Stack.Reserve (bytes-n) _)] at h
  obtain ⟨a, b, union, disj, stack, c, tail, joined, sep, values, _⟩ := h
  exact ⟨tail, aligned, a, b, union, disj, stack, c, tail, joined, sep, values, rfl⟩

private theorem caller_eq (r : Reg64s) (xs : Array UInt64) (rest : DataMem)
    (fits : xs.size * 8 ≤ 2 ^ 64) :
    caller r rest 0 (actuals [.array .u64] xs) = inputWords xs r.X1 rest := by
  rw [inputWords_bytes xs r.X1 rest fits]
  have same : packed .u64 xs = xs.toList.flatMap UInt64.toBytes := by
    unfold packed
    congr 1
    funext x
    rw [Cde.Scalar.toBits_u64, UInt64.toBytes, ← Preservation.storeValue_bytes]
    change Int.toBytes 8 (x.toBitVec.setWidth 64).toInt = _
    rw [BitVec.setWidth_eq]
  change Eq ((packed .u64 xs).At r.X1.toBitVec) ⋆ Eq rest = _
  rw [same]

/-- Transfer a source proof through the generic compiler theorem and the
machine simulation. A valid reference call supplies the comparison result.
The optimized call can use a separate buffer and its own stack budget. -/
theorem ArrayRefinement.compile_spec (rel : ArrayRefinement fs.program fast.program bytes optBytes)
    (ref : Standalone fs name) (opt : Standalone fast other) (bound : bytes ≤ 32784)
    (kernel : CdeTop.Kernel [.array .u64] .u64)
    (compiled : AArch64Cde.compileKernel name kernel = .ok fs)
    (spec : Array UInt64 → UInt64) (correct : ∀ xs, Semantics.evalKernel kernel xs = .ok (spec xs)) :
    ∃ budget, budget ≤ 32784 ∧ ∀ (input : Array UInt64) (d : MachineData) (rest : DataMem),
      input.size * 8 ≤ 2 ^ 64 → d.regs.X0 = input.size.toUInt64 →
      Runner.Ready budget (inputWords input d.regs.X1 rest) d →
      ∀ (e : MachineData) (mem : DataMem), e.regs.X0 = input.size.toUInt64 →
        Runner.Ready optBytes (inputWords input e.regs.X1 mem) e →
        ∃ out, Finishes (fast.execute other e) (.ok out) ∧
          Runner.Restores optBytes (inputWords input e.regs.X1 mem) e out ∧
          out.regs.X0 = spec input := by
  obtain ⟨n, limit, _, compiler⟩ := compileKernel_execute_correct kernel compiled
  refine ⟨max bytes n, by omega, ?_⟩
  intro input d rest fits len ready e mem len' ready'
  obtain ⟨tail, call⟩ := smaller (n := n) (by omega) (by omega) ready
  obtain ⟨_, call'⟩ := smaller (n := bytes) (by omega) (by omega) ready
  have passed : Passed d.regs 0 (actuals [.array .u64] input) :=
    ⟨len, by change input.size < 2 ^ 64; omega, fits, trivial⟩
  rw [← caller_eq d.regs input tail fits] at call
  have result := compiler input d tail passed call
  rw [correct] at result
  obtain ⟨s, ⟨_, value⟩, ran⟩ := result
  rw [Runtime.decode, ← Cde.Scalar.toBits_u64, Cde.Scalar.ofBits_toBits] at value
  obtain ⟨r, out, slow, fastRun, _, saved, equal⟩ :=
    rel.execute ref opt fits len call' len' ready'
  obtain rfl := Except.ok.inj (ran.unique slow)
  exact ⟨out, fastRun, saved, equal.symm.trans value⟩

end LeanGen.AArch64
