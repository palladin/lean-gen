import LeanGen.X64Cde
import LeanGen.Kraken.Selection
import LeanGenX64.Layout

/-! Compile directly into Kraken's System V x86-64 program representation.
This import closure contains only the x86-64 instruction set. -/

set_option autoImplicit false

namespace LeanGen.X64

/-- Lower a fragment at its step index in the containing module. Division
labels depend on the index even when no earlier instructions are executed. -/
def segment (code : List Step) (i : Nat) : Program :=
  (code.mapIdx (fun j => lowerStep (j + i))).flatten

theorem segment_append (a b : List Step) (i : Nat) :
    segment (a ++ b) i = segment a i ++ segment b (a.length + i) := by
  simp [segment, List.mapIdx_append, Nat.add_assoc]

end LeanGen.X64

namespace LeanGen.X64Cde

def compileProgram {α : Type} (m : top.Module α) [CdeTop.CheckExport top α] : Except String Program :=
  (compileModule m).bind fun fs => X64.prepare (X64.Module.plan fs)

def kernelProgram {ps : List CdeTop.Param} {r : Cde.Scalar} (name : String)
    (p : CdeTop.Kernel ps r) : Except String Program :=
  compileProgram (p.define name top)

def mutArrayProgram {k r : Cde.Scalar} (name : String) (p : CdeTop.MutArrayKernel k r) :
    Except String Program :=
  (compileMutArray name p).bind fun f => X64.prepare f.code.toArray

/-- Check the expanded AST itself, including all division labels. -/
theorem compileProgram_layout {α : Type} {m : top.Module α} [CdeTop.CheckExport top α]
    {p : Program} (compiled : compileProgram m = .ok p) : X64.CodeLayout.Checked p := by
  obtain ⟨_, _, out⟩ := CdeTop.exists_of_bind_eq_ok compiled
  exact (X64.prepare_ok.mp out).2

theorem kernelProgram_layout {ps : List CdeTop.Param} {r : Cde.Scalar} {name : String}
    {k : CdeTop.Kernel ps r} {p : Program} (compiled : kernelProgram name k = .ok p) :
    X64.CodeLayout.Checked p :=
  compileProgram_layout compiled

theorem mutArrayProgram_layout {k r : Cde.Scalar} {name : String}
    {kernel : CdeTop.MutArrayKernel k r} {p : Program} (compiled : mutArrayProgram name kernel = .ok p) :
    X64.CodeLayout.Checked p := by
  obtain ⟨_, _, out⟩ := CdeTop.exists_of_bind_eq_ok compiled
  exact (X64.prepare_ok.mp out).2

end LeanGen.X64Cde
