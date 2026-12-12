import LeanGenX64.Preservation.Segment

/-! Control transfers in the linked image. Branch targets follow from the
actual label directives and Kraken's uniqueness condition. -/

set_option autoImplicit false
namespace LeanGen.X64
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


theorem relative (a b : Int64) :
    (a + (b - a)).toBitVec = b.toBitVec := by
  rw [Int64.add_comm, Int64.sub_add_cancel]

theorem jump (hd : ∃ tail, m.program.drop k = lowerStep 0 (.jump name) ++ tail)
    (hj : m.program[j]? = some (.label name)) (h : P (m.atPC j d)) :
    m.step (m.atPC k d) P := by
  obtain ⟨tail, hd⟩ := hd
  change m.program.drop k = Frame.op (.jmp (rel name)) :: tail at hd
  apply Image.instruction (Frame.head hd)
  letI := m.program.toExecutable.labels
  simp only [Instr.interp, Operation.interp, RelRegOrMem.interp, rel, ConstExpr.interp!,
    relative, Int64.ofBitVec_toBitVec, Kraken.Labels.label!_of_label? (Image.resolve hj), Kraken.Effects.All]
  exact h

theorem branch {zero : Bool} (hd : ∃ tail, m.program.drop k =
      lowerStep 0 (.branchZero .lhs zero name) ++ tail)
    (hj : m.program[j]? = some (.label name)) :
    Eventually m.step (fun q => ∃ flags, q = m.atPC
      (if decide (d.regs.rax = 0) = zero then j else k+2) {d with status := flags}) (m.atPC k d) := by
  obtain ⟨tail, hd⟩ := hd
  change m.program.drop k = Frame.op (.test (.reg .rax) (.reg .rax)) ::
    Frame.op (.jcc (if zero then .z else .nz) name) :: tail at hd
  apply m.lift
  apply step_at (Frame.head hd)
  intro af
  apply step_at (Frame.head (Frame.next hd))
  letI := m.program.toExecutable.labels
  have lab := Kraken.Labels.label!_of_label? (Image.resolve hj)
  have read : d.regs.get (.rax : Reg .W64) = d.regs.rax.toBitVec := by
    simp [Reg64s.get,Reg64s.get64,Reg.base,Reg.offset,Reg.rax,BitVec.take,BitVec.drop,
      BitVec.extractLsb',Width.bits]
  have z : (d.regs.rax.toBitVec == BitVec.zero Width.W64.bits) = decide (d.regs.rax = 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    exact UInt64.toBitVec_inj
  cases zero <;> by_cases hz : d.regs.rax = 0 <;>
    simp only [Directive.interp,Instr.interp,Operation.interp, CondCode.interp, StatusFlags.from_result,
      read, BitVec.and_self, z, hz, lab, Kraken.Effects.All, decide_true, decide_false, Bool.not_false,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;>
    exact .done _ ⟨_,rfl⟩

def Flags (I : MachineData → Prop) : Prop :=
  ∀ ⦃d⦄, I d → ∀ f, I {d with status := f}

def CanPush (d : MachineData) : Prop :=
  ∃ x, Mem.loadInt d.dmem (d.regs.rsp.toBitVec - 8) 8 = some x

theorem abort (hd : ∃ tail, m.program.drop k = lowerStep 0 (.call "abort" 0) ++ tail)
    (linked : "abort" ∈ Kraken.Program.labels m.program) (space : CanPush d) :
    m.step (m.atPC k d) m.aborts := by
  obtain ⟨suffix,hd⟩ := hd
  change m.program.drop k = Frame.op (.call (rel "abort")) ::
    Frame.op (.mov (.reg .rdi) (.reg .rax)) :: suffix at hd
  apply Image.instruction (Frame.head hd)
  letI := m.program.toExecutable.labels
  have target := Option.eq_some_of_isSome (Kraken.label?_isSome_of_mem (p := m.program) linked)
  obtain ⟨v,hv⟩ := space
  change Mem.loadInt d.dmem (d.regs.get64 .rsp - Width.W64.bytesv) Width.W64.bytes = _ at hv
  simp only [Instr.interp, Operation.interp, RelRegOrMem.interp, rel, ConstExpr.interp!, relative,
    Int64.ofBitVec_toBitVec, MachineData.store, hv, Kraken.Effects.All_require_write_access,
    Kraken.Labels.label!_of_label? target, Kraken.Effects.All]
  exact target

end Preservation
end LeanGen.X64
