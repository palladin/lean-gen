import LeanGen.Kraken.Preservation.Load
import LeanGen.Kraken.LeafCorrectness
import LeanGen.Kraken.Call

/-! Source-to-machine agreement for standalone kernels with arbitrary
signatures. The image may include separately linked runtime helpers. -/

set_option autoImplicit false
namespace LeanGen.AArch64
namespace Preservation

open Kraken.AArch64.AAPCS64
open Std.ExtHashMap
open CdeTop (Param ProcArgs Kernel)
open CdeTop.Operations (Derives)
open AArch64Cde (kernelOperations resultAction)

def helper (m : Image) (bytes : Nat) (name : String) (fn : UInt64 → UInt64 → UInt64 → UInt64) : Prop :=
  ∀ i, m.program[i]? = some (instr (.BL (.label name))) →
  ∃ h : name ∈ Kraken.Program.labels m.program, ∀ R : DataMem → Prop,
    Kraken.CallSpec m.mode.step m.program name (m.pc (i+1)) (Call bytes R (m.pc (i+1)))
      (helperResult fn (Ret bytes R (m.pc (i+1)))) h

/-- Only references actually present in the image require a linked symbol.
The stack allowance for external calls is separate from the kernel frame. -/
structure RuntimeLinked (m : Image) (bytes : Nat) : Prop where
  abort : instr (.BL (.label "abort")) ∈ m.program → "abort" ∈ Kraken.Program.labels m.program
  cast : helper m bytes "lean_gen_cast" Runtime.cast
  f32 : helper m bytes "lean_gen_f32" Runtime.f32
  f64 : helper m bytes "lean_gen_f64" Runtime.f64

def outside (d : MachineData) (frame extra : Nat) (rest : DataMem) (args : List Actual) :=
  Kraken.Stack.Reserve extra (d.regs.SP.toBitVec - BitVec.ofNat 64 frame) ⋆
    caller d.regs rest 0 args

/-- Agreement at the entry point of one concrete image, for every
well-formed machine call with the given stack reservations. -/
def RunsKernel {ps : List Param} {k : Cde.Scalar} (m : Image) (bytes extra : Nat)
    (source : ProcArgs ps → Except Semantics.Fault k.denote) : Prop :=
  ∀ (xs : ProcArgs ps) (initial : MachineData) (ra : Int64) (rest : DataMem),
    let inputs := actuals ps xs
    let preserved := outside initial bytes extra rest inputs
    Passed initial.regs 0 inputs → Call bytes preserved ra initial →
    Observes m (source xs) (fun x q =>
      q.pc = ra ∧ Ret bytes preserved ra initial q.data ∧ Runtime.decode k q.data.regs.X0 = x)
      (m.atPC 0 initial)

/-- A single stack requirement works for every input and placement of the
compiled procedure. The fault and divergence observations use the same
entry machine state as a successful return. -/
def Agrees {ps : List Param} {k : Cde.Scalar} (name : String) (fs : Module)
    (source : ProcArgs ps → Except Semantics.Fault k.denote) : Prop :=
  ∃ bytes : Nat, bytes ≤ 32784 ∧ bytes % 16 = 0 ∧
    ∀ (m : Image) (tail : Program), m.program = fs.program ++ tail →
    m.program[0]? = some (.label name) ∧
    ∀ (extra : Nat), RuntimeLinked m extra →
      RunsKernel (ps := ps) (k := k) m bytes extra source

def KernelCorrect {ps : List Param} {k : Cde.Scalar} (p : Kernel ps k) : Prop :=
  ∀ {name : String} {fs : Module}, AArch64Cde.compileKernel name p = .ok fs →
    ∃ f, Semantics.runKernel name p = .ok f ∧
      Agrees (ps := ps) (k := k) name fs (Semantics.applyInputs ps f)

def Activation.result (c : Activation) (ret : Slot) (k : Cde.Scalar) (x : k.denote)
    (d : MachineData) : Prop :=
  c.inside d ∧ ∃ w v, c.storage w d ∧ Holds c w ret v ∧ Runtime.decode k v = x

theorem return_exec {s t : BuildState} {m : Image} {o : Nat} {ret : Slot}
    {k : Cde.Scalar} {c : Activation}
    (built : (Build.load .X0 ret).run s = .ok ((), t)) (placed : Loaded m o t)
    (x : k.denote) :
    Simulates m o s t (.ok ()) (c.result ret k x)
      (fun _ d => c.inside d ∧ Runtime.decode k d.regs.X0 = x) := by
  intro d hd
  obtain ⟨⟨_, sp, saved⟩, w, v, ⟨hm, fp, lr⟩, value, decode⟩ := hd
  apply m.lift
  apply load_exec (r := d.regs) (flags := d.status) built placed sp value _ d.dmem hm
  intro mem memory
  apply Eventually.done
  exact ⟨rfl, ⟨⟨_, memory, fp, lr⟩, sp, saved⟩, decode⟩

theorem selector_signature {name : String} {ps : List Param} {k : Cde.Scalar}
    {body : CdeTop.Link.Term} {f : AArch64.Function}
    (h : leaf? ⟨name, ps, k, body⟩ = some f) : ps = [.base .u64] ∧ k = .u64 := by
  have sig := Leaf.selected_code h
  exact ⟨sig.1, sig.2.1⟩

private theorem leaf_agrees {name : String} {p : Kernel [.base .u64] .u64} {f : AArch64.Function}
    (selected : leaf? ⟨name, [.base .u64], .u64, (p AArch64Cde.top).describe {}⟩ = some f) :
    Agrees (ps := [.base .u64]) (k := .u64) name #[f] (Semantics.evalKernel p) := by
  refine ⟨0, by decide, rfl, ?_⟩
  intro m tail linked
  rw [show Module.program #[f] = f.code by simp [Module.program]] at linked
  constructor
  · obtain ⟨_, _, _, _, _, _, _, shape⟩ := Leaf.selected_code selected
    rw [linked, shape]
    rfl
  intro extra _ xs d ra rest inputs preserved passed entry
  have input : d.regs.X0 = xs := by
    have raw : d.regs.X0 = (Cde.Scalar.u64.toBits xs).toUInt64 := passed.1
    rw [Cde.Scalar.toBits_u64, Nat.toUInt64, UInt64.ofNat_toNat] at raw
    exact raw
  have run := m.lift (Leaf.selected_exec (p := p) selected linked d ra entry.2.1)
  rw [← input]
  obtain ⟨q, _, val, _⟩ := reached (m := m) run
  rw [val]
  refine eventually_weaken _ _ _ _ ?_ run
  intro q hq
  obtain ⟨pc, ret, eq⟩ := hq
  have same := Except.ok.inj (ret.symm.trans val)
  refine ⟨pc, ?_, ?_⟩
  · rw [eq]
    exact ⟨rfl, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, entry.2.2⟩
  · rw [← same, Runtime.decode, ← Cde.Scalar.toBits_u64, Cde.Scalar.ofBits_toBits]


/-- A typed export in this image can be called at its actual entry label,
with any read-only argument representations and any caller-owned remainder. -/
def Callee (m : Image) (bytes : Nat) (name : String) (ps : List Param) (k : Cde.Scalar)
    (source : ProcArgs ps → Except Semantics.Fault k.denote) : Prop :=
  ∃ idx : Nat, m.program[idx]? = some (.label name) ∧
  ∀ (xs : ProcArgs ps) (d : MachineData) (ra : Int64) (P : DataMem → Prop),
    Conforms d.regs P 0 (actuals ps xs) → Call bytes P ra d →
    Observes m (source xs) (fun x q =>
      q.pc = ra ∧ Ret bytes P ra d q.data ∧ Admissible (.scalar k) q.data.regs.X0 ∧
        Runtime.decode k q.data.regs.X0 = x) (m.atPC idx d)

def BodyCorrect : Prop :=
  ∀ {env : Cde.Dim.Env} {k : Cde.Scalar} {R : Relation env} {s t : BuildState}
    {a : (Semantics.kernelOperations env).Stm .closed (.scalar k)}
    {b : kernelOperations.Stm .closed (.scalar k)} {ret : Slot} {name : String}
    {args : List Actual} {m : Image} {o extra : Nat} {rest : DataMem} {c : Activation},
    Formals env (empty env) {name} args R s →
    Derives R (.stm .closed (.scalar k)) a b →
    (resultAction b).run s = .ok (ret, t) →
    Loaded m o t → t.size ≤ c.final.size → RuntimeLinked m extra →
    c.caller = outside c.initial (Build.frameBytes c.final + 16) extra rest args →
    Passed c.initial.regs 0 args →
    Simulates m o s t (Semantics.executeWith env a) (c.filled s.params.size) (c.result ret k)

theorem has_inputs (ps : List Param) : Nonempty (ProcArgs ps) := by
  induction ps with
  | nil => exact ⟨()⟩
  | cons p ps ih =>
    obtain ⟨args⟩ := ih
    cases p with
    | base k => exact ⟨ProcArgs.cons _ _ (k.ofBits 0) args⟩
    | array k => exact ⟨ProcArgs.cons _ _ #[] args⟩

private theorem regular_agrees {ps : List Param} {k : Cde.Scalar} {p : Kernel ps k}
    {name : String} {fs : Module} (compiled : AArch64Cde.compileKernel name p = .ok fs)
    (regular : leaf? ⟨name, ps, k, (p AArch64Cde.top).describe {}⟩ = none)
    (bodies : BodyCorrect) :
    Agrees (ps := ps) (k := k) name fs (Semantics.evalKernel p) := by
  obtain ⟨ret, mid, final, entry, last, rfl⟩ := kernel_entry compiled regular
  have load := Forward.load _ _ last
  have bound : final.size ≤ 32768 := by
    obtain ⟨xs⟩ := has_inputs ps
    have room := (entry xs).forward.2.2
    have fresh := load.space
    dsimp only at room
    omega
  refine ⟨Build.frameBytes final + 16, by unfold Build.frameBytes; omega,
    by unfold Build.frameBytes; omega, ?_⟩
  intro m tail linked
  rw [show Module.program #[Build.finish name (.scalar k) final] =
      (Build.finish name (.scalar k) final).code by simp [Module.program]] at linked
  refine ⟨by rw [linked]; rfl, ?_⟩
  intro extra runtime xs initial ra rest inputs preserved passed call
  let c : Activation := ⟨preserved, ra, initial, final, bound, 0, .empty, fun _ => 0, call⟩
  have link : c.linked m name k tail := by simpa only [show c.index = 0 from rfl, List.drop_zero, Activation.linked] using linked
  have placed := c.loaded link
  have midPlaced := placed.before load
  apply c.call rfl link
  obtain ⟨R, s, a, b, formals, derived, value, built⟩ := (entry xs).opened
  obtain ⟨ctx, _⟩ := formals.forward ⟨fun h => False.elim h, fun h => False.elim h⟩
  have e := Forward.result (derived.interpret Forward.laws ctx) built
  have setup := formals.execute c rfl (Nat.le_trans e.size load.size)
    (midPlaced.before e) (passed.conforms (rest := rest))
  have work := bodies (c := c) (rest := rest) formals derived built midPlaced load.size runtime rfl passed
  rw [value]
  intro d hd
  refine Observes.before (setup d (Activation.filled_zero hd)) ?_
  intro u hu
  refine (work.post hu).after ?_
  intro x v hv
  exact (return_exec last placed x).post hv

/-- Reduction of full compiler correctness to the statement interpretation.
Includes the selector, linking, every procedure argument, the function
frame, the result load, and return. -/
theorem kernel_correct_of_body (bodies : BodyCorrect) {ps : List Param} {k : Cde.Scalar}
    (p : Kernel ps k) : KernelCorrect p := by
  intro name fs compiled
  refine ⟨_, runKernel_of_compileKernel compiled, ?_⟩
  rw [show Semantics.applyInputs ps (Semantics.kernelFunction p) = Semantics.evalKernel p from
    funext (Semantics.applyInputs_kernelFunction p)]
  cases chosen : leaf? ⟨name, ps, k, (p AArch64Cde.top).describe {}⟩ with
  | none => exact regular_agrees compiled chosen bodies
  | some f =>
    obtain ⟨rfl, rfl⟩ := selector_signature chosen
    have eq := AArch64Cde.compileKernel_of_leaf (p := p)
      (AArch64Cde.validate_of_compileKernel compiled) chosen
    obtain rfl := Except.ok.inj (compiled.symm.trans eq)
    exact leaf_agrees chosen

end Preservation
end LeanGen.AArch64
