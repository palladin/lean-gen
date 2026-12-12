import LeanGen.Kraken.Preservation.Flow

/-! Control transfers in the linked image. Branch targets follow from the
actual label directives and Kraken's uniqueness condition. -/

set_option autoImplicit false
namespace LeanGen.AArch64
namespace Preservation

variable {m : Image} {k j : Nat} {name : String} {P : MachineState → Prop}
    {d : MachineData}

theorem Image.find_label (hd : m.program[j]? = some (.label name)) :
    m.program.findIdx? (·.isLabel name) = some j := by
  have unique := m.layout.unique_labels
  generalize m.program = p at hd unique ⊢
  induction p generalizing j with
  | nil => simp at hd
  | cons a p ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hd
      subst a
      simp [List.findIdx?_cons, Kraken.Directive.isLabel]
    | succ j =>
      simp only [List.getElem?_cons_succ] at hd
      have inside : name ∈ Kraken.Program.labels p := by
        apply List.mem_filterMap.mpr
        exact ⟨_, List.mem_of_getElem? hd, rfl⟩
      have previous : (Kraken.Program.labels p).Nodup := by
        cases a with
        | label l => exact (List.nodup_cons.mp (show (l :: Kraken.Program.labels p).Nodup from unique)).2
        | _ => exact unique
      rw [List.findIdx?_cons, ih hd previous]
      have miss : a.isLabel name = false := by
        cases a with
        | label l =>
          change (l :: Kraken.Program.labels p).Nodup at unique
          have ne : l ≠ name := fun eq => (List.nodup_cons.mp unique).1 (eq.symm ▸ inside)
          simp [Kraken.Directive.isLabel, ne]
        | _ => rfl
      rw [miss]
      rfl

theorem Image.resolve (hd : m.program[j]? = some (.label name)) :
    m.program.toExecutable.labels.label? name = some (m.pc j) :=
  Kraken.label?_eq_some_addrOf (Image.find_label hd)

/-- Every instruction, unlike a label, occupies a positive number of bytes. -/
theorem Image.instruction {i : Instr} (hd : m.program[k]? = some (.instr i))
    (h : letI := m.program.toExecutable.labels
         (i.interp d ⟨m.pc k, m.pc (k+1)⟩ (fun u => .done (m.atPC (k+1) u))
           (fun a u => .done ⟨u,a⟩)).All P) : m.step (m.atPC k d) P := by
  have hc : m.program.toExecutable.program[k]? = some
      {directive := .instr i, size := m.layout.size k} := by
    simp [Kraken.Layout.apply_getElem?, hd]
  have hsucc := m.program.toExecutable.addrOf_succ hc
  letI := m.program.toExecutable.labels
  have pos : 0 < m.layout.size k := by
    simp only [Kraken.Layout.size, hd]
    exact m.layout.instrSize_pos k
  apply m.ordinary
  unfold step1 Executable.step
  dsimp only [Image.atPC, Image.pc]
  rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix
    (Kraken.Program.directivesAtAddress_addrOf m.program hd pos)]
  cases hs : m.layout.size k with
  | zero => omega
  | succ n =>
    simpa [Directives.interp, hsucc, hs, Image.pc, Image.atPC, Directive.interp] using h

theorem jump (hd : m.program[k]? = some (instr (.B (.label name))))
    (hj : m.program[j]? = some (.label name)) (h : P (m.atPC j d)) :
    m.step (m.atPC k d) P := by
  apply Image.instruction hd
  letI := m.program.toExecutable.labels
  change P ⟨d, Kraken.label! name⟩
  rw [Kraken.Labels.label!_of_label? (Image.resolve hj)]
  exact h


theorem cbz (hd : m.program[k]? = some (instr (.CBZ .X9 (.label name))))
    (hj : m.program[j]? = some (.label name))
    (h : P (m.atPC (if d.regs.X9 = 0 then j else k+1) d)) : m.step (m.atPC k d) P := by
  apply Image.instruction hd
  letI := m.program.toExecutable.labels
  have lab := Kraken.Labels.label!_of_label? (Image.resolve hj)
  have zero : (d.regs.getRegOrZr (.X9 : RegOrZr .W64) == 0) = decide (d.regs.X9 = 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, Reaches.regZr]
    exact UInt64.toBitVec_inj
  by_cases eq : d.regs.X9 = 0 <;>
    simp only [Instr.interp, Operation.interp, zero, eq, decide_true, decide_false, Bool.false_eq_true,
      ↓reduceIte, ConstExpr.evalBranchTarget, ConstExpr.interp!, lab, Kraken.Effects.All] at h ⊢ <;> exact h

theorem cbnz (hd : m.program[k]? = some (instr (.CBNZ .X9 (.label name))))
    (hj : m.program[j]? = some (.label name))
    (h : P (m.atPC (if d.regs.X9 = 0 then k+1 else j) d)) : m.step (m.atPC k d) P := by
  apply Image.instruction hd
  letI := m.program.toExecutable.labels
  have lab := Kraken.Labels.label!_of_label? (Image.resolve hj)
  have zero : (d.regs.getRegOrZr (.X9 : RegOrZr .W64) != 0) = !(decide (d.regs.X9 = 0)) := by
    apply congrArg Bool.not
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, Reaches.regZr]
    exact UInt64.toBitVec_inj
  by_cases eq : d.regs.X9 = 0 <;>
    simp only [Instr.interp, Operation.interp, zero, eq, decide_true, decide_false, Bool.not_false,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, ConstExpr.evalBranchTarget,
      ConstExpr.interp!, lab, Kraken.Effects.All] at h ⊢ <;> exact h

theorem abort (hd : m.program[k]? = some (instr (.BL (.label "abort"))))
    (linked : "abort" ∈ Kraken.Program.labels m.program) :
    m.step (m.atPC k d) m.aborts := by
  apply Image.instruction hd
  letI := m.program.toExecutable.labels
  have target := Option.eq_some_of_isSome (Kraken.label?_isSome_of_mem (p := m.program) linked)
  simp only [Instr.interp, Operation.interp, ConstExpr.evalBranchTarget, ConstExpr.interp!,
    Kraken.Labels.label!_of_label? target, MachineData.setRegOrZr, Kraken.Effects.All]
  exact target

end Preservation
end LeanGen.AArch64
