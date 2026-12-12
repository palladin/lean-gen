import LeanGenX64.Preservation.Kernel

/-! Specialize compiler correctness to the actual Kraken image constructed by
the bounded runner. The unbounded relation includes the three external
operations implemented by the runner. Ordinary steps use Kraken. -/

set_option autoImplicit false
namespace LeanGen.X64
open CdeTop (Param Kernel MutArrayKernel Declared Prototype References KernelModule)
open Preservation (Image Mode NumericHelper RuntimeLinked)
open Kraken.X64.SysV

variable {p : Program} {fs : Module} {name : String} {ps : List Param} {k r : Cde.Scalar}

/-- The exact addresses, instructions and labels of the runner's executable. -/
def CodeLayout.Checked.runnerImage (h : CodeLayout.Checked p) : Image :=
  ⟨p ++ boundaries, h.runner.layout, .runner⟩

theorem CodeLayout.Checked.runner_eq (h : CodeLayout.Checked p) :
    Program.fakeLayout (p ++ boundaries) = h.runnerImage.program.toExecutable :=
  h.runner.fakeLayout_eq

namespace CodeLayout.Checked

variable {m : Image} {k : Nat} {s : MachineState} {P : MachineState → Prop}
    (h : CodeLayout.Checked p)

private theorem next_pc {d : Directive} (atIndex : m.program[k]? = some d) :
    m.pc (k+1) = m.pc k + .ofNat (m.layout.size k) := by
  have item : m.program.toExecutable.program[k]? = some
      { directive := d, size := m.layout.size k } := by
    simp [Kraken.Layout.apply_getElem?, atIndex]
  exact m.program.toExecutable.addrOf_succ item

private theorem cannot_step (atIndex : m.program[k]? = some boundaryWord)
    (step : step1 m.program.toExecutable s P) : s.pc ≠ m.pc k := by
  rintro pc
  have size : m.layout.size k = 4 := by rw [Kraken.Layout.size, atIndex]; rfl
  letI := m.program.toExecutable.labels
  unfold step1 Executable.step at step
  dsimp only at step
  rw [pc, Directives.interp_directivesAtAddress_of_zeroSizePrefix
    (Kraken.Program.directivesAtAddress_addrOf m.program atIndex (by omega))] at step
  simp only [Directives.interp, boundaryWord, Directive.interp, Kraken.Effects.All] at step

private theorem label_pc (label : m.program[k]? = some (.label name)) :
    m.pc (k+1) = m.pc k := by
  have size : m.layout.size k = 0 := by rw [Kraken.Layout.size, label]
  rw [next_pc label, size, show Int64.ofNat 0 = 0 from rfl, Int64.add_zero]

theorem suffix (i : Nat) :
    h.runnerImage.program[p.length+i]? = boundaries[i]? := by
  change (p ++ boundaries)[p.length+i]? = _
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

abbrev addr (i : Nat) := h.runnerImage.pc (p.length+i)

theorem boundary {i : Nat} (label : boundaries[i]? = some (.label name)) :
    h.runnerImage.program.toExecutable.labels.label? name = some (h.addr (i+1)) := by
  have placed := (h.suffix i).trans label
  rw [Image.resolve placed, ← label_pc placed]
  rfl

/-- A nonempty word separates its address from every later directive.
Kraken's layout bound rules out wrapping back to the same address. -/
theorem distinct {i j : Nat} (word : boundaries[i]? = some boundaryWord)
    (lt : i < j) : h.addr i ≠ h.addr j := by
  intro eq
  let e := h.runnerImage.program.toExecutable
  have placed := (h.suffix i).trans word
  have size : h.runnerImage.layout.size (p.length+i) = 4 := by
    rw [Kraken.Layout.size, placed]; rfl
  have item : e.program[p.length+i]? = some { directive := boundaryWord, size := 4 } := by
    simp [e, Kraken.Layout.apply_getElem?, placed, size]
  have same := Kraken.Program.sizeBefore_eq_of_addrOf_eq h.runnerImage.program eq
  have order : e.sizeBefore (p.length+i+1) ≤ e.sizeBefore (p.length+j) :=
    e.sizeBefore_mono (by omega)
  rw [e.sizeBefore_succ item] at order
  change e.sizeBefore (p.length+i) + 4 ≤ e.sizeBefore (p.length+j) at order
  change e.sizeBefore (p.length+i) = e.sizeBefore (p.length+j) at same
  omega

theorem blocked {i : Nat} (word : boundaries[i]? = some boundaryWord)
    (step : step1 h.runnerImage.program.toExecutable s P) : s.pc ≠ h.addr i :=
  cannot_step ((h.suffix i).trans word) step

theorem inactive {i : Nat} (label : boundaries[i]? = some (.label name))
    (word : boundaries[i+1]? = some boundaryWord)
    (step : step1 h.runnerImage.program.toExecutable s P) :
    h.runnerImage.program.toExecutable.labels.label? name ≠ some s.pc := by
  rw [h.boundary label]
  exact fun eq => h.blocked word step (Option.some.inj eq.symm)

end CodeLayout.Checked

namespace Preservation.NumericHelper

/-- Index of the helper label in the runtime suffix. -/
def index : NumericHelper → Nat
  | .cast => 4
  | .f32 => 6
  | .f64 => 8

theorem label (op : NumericHelper) : boundaries[op.index]? = some (.label op.symbol) := by
  cases op <;> rfl

theorem word (op : NumericHelper) : boundaries[op.index+1]? = some boundaryWord := by
  cases op <;> rfl

theorem guarded (op : NumericHelper) (h : CodeLayout.Checked p) :
    op.Guarded h.runnerImage.program.toExecutable :=
  fun _ _ st => h.inactive op.label op.word st


/-- A helper writes rax. The actual return instruction reads the address
pushed by CALL and advances rsp by one word. -/
theorem linked (op : NumericHelper) (h : CodeLayout.Checked p) :
    Preservation.helper h.runnerImage 8 op.symbol op.eval := by
  intro i _
  have placed := (h.suffix op.index).trans op.label
  refine ⟨_,placed,?_⟩
  intro P t initial
  obtain ⟨align,df,mem⟩ := initial
  refine Eventually.step _ _ (Or.inr ⟨op,op.guarded h,Image.resolve placed,align,?_⟩)
    (fun _ hit => .done _ hit)
  have read := Mem.loadInt_sep _ _ Width.W64.bytes _ _ mem (Int.toBytes_length _ _) (by decide)
  simp only [helperReturn,Instr.interp,Operation.interp,Reg64s.get64,MachineData.load,read,
    Kraken.Effects.All_require_read_access,Kraken.Effects.All]
  refine ⟨?_,⟨rfl,df,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,?_⟩,rfl⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · exact Kraken.Stack.Owned.intro mem (Int.toBytes_length _ _)

end Preservation.NumericHelper

/-- All runtime obligations follow from the checked runner image. -/
theorem CodeLayout.Checked.runtime (h : CodeLayout.Checked p) :
    RuntimeLinked h.runnerImage 8 := by
  refine ⟨Nat.le_refl _,by decide,?_,NumericHelper.cast.linked h,
    NumericHelper.f32.linked h,NumericHelper.f64.linked h⟩
  intro _
  change "abort" ∈ Kraken.Program.labels (p ++ boundaries)
  rw [Kraken.Program.labels, List.filterMap_append]
  exact List.mem_append.mpr (.inr (by decide))

end LeanGen.X64
