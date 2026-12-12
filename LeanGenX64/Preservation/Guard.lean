import LeanGenX64.Preservation.Divide
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
namespace LeanGen.X64.Preservation.Division
open Frame (Runs head next)
variable {m : Image} {k j : Nat} {tail : Program} {t : MachineData} {post : MachineState → Prop}

def Checks (d : Directive) (r : Reg64s) (b : Bool) : Prop :=
  ∀ {m : Image} {k : Nat} {post : MachineState → Prop}
    {z : RegZmms} {a : StatusFlags} {data : DataMem},
    m.program[k]? = some d →
    (∀ flags : StatusFlags, flags.zf = b → Runs m.program (k+1) ⟨r,z,flags,false,data⟩ post) →
    Runs m.program k ⟨r,z,a,false,data⟩ post

abbrev testZero := op (.test (.reg .r12) (.reg .r12))
abbrev testMinus := op (.cmp (.reg .r12) (.imm (.int64 (-1))))
abbrev clear := op (.xor (.reg .rax) (.reg .rax))
abbrev negate := op (.neg (.reg .rax))

theorem test (r : Reg64s) : Checks testZero r (r.r12.toBitVec == 0) := by
  intro m k post z a data h cont
  apply step_at h
  intro af
  simp only [Reg.r12,get64_low,Reg64s.get64,BitVec.and_self,Kraken.Effects.All]
  exact cont _ rfl

theorem minus (r : Reg64s) : Checks testMinus r (r.r12.toBitVec == -1) := by
  intro m k post z a data h cont
  apply step_at h
  simp only [testMinus,op,Directive.interp,Instr.interp,Operation.interp,Operand.interp,RegOrMem.interp,
    Reg.r12,get64_low,Reg64s.get64,ConstExpr.interp!,Kraken.Effects.All]
  apply cont
  exact (flag_zero r.r12.toBitVec (-1)).trans (by rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq])

theorem zero (r : Reg64s) : Block [clear] r {r with rax := 0} := by
  intro m k tail post z a data h cont
  apply step_at (head h)
  simp only [clear,op,Directive.interp,Instr.interp,Operation.interp,Operand.interp,RegOrMem.interp,
    BitVec.xor_self,MachineData.set,Kraken.Effects.All]
  intro af
  exact cont _

theorem neg (r : Reg64s) : Block [negate] r {r with rax := .ofBitVec (-r.rax.toBitVec)} := by
  intro m k tail post z a data h cont
  apply step_at (head h)
  simp only [negate,op,Directive.interp,Instr.interp,Operation.interp,RegOrMem.interp,
    Reg.rax,get64_low,Reg64s.get64,MachineData.set,Kraken.Effects.All]
  exact cont _

theorem endLabel {r r' : Reg64s} {body : Program} (done : String)
    (b : Block body r r') : Block (body ++ [.label done]) r r' := by
  intro m k tail post z a data h cont
  rw [List.append_assoc] at h
  apply b h
  intro flags
  apply label (head (after h))
  simp only [List.length_append,List.length_cons,List.length_nil,Nat.add_assoc] at cont ⊢
  exact cont flags

def guarded (check fast : Directive) (run done : String) (body : Program) : Program :=
  check :: op (.jcc .nz run) :: fast :: op (.jmp (rel done)) :: .label run :: body ++ [.label done]

theorem movePC (h : Runs m.program k t post) (eq : k = j) : Runs m.program j t post := eq ▸ h

theorem guard {r r' : Reg64s} {check fast : Directive} {run done : String}
    {body : Program} {b : Bool} (flag : Checks check r b)
    (shortcut : b = true → Block [fast] r r')
    (normal : b = false → Block (body ++ [.label done]) r r') :
    Block (guarded check fast run done body) r r' := by
  intro m k tail post z a data h cont
  simp only [guarded,List.cons_append,List.append_assoc,List.length_append,
    List.length_cons,List.length_nil,Nat.add_assoc] at h cont
  have fall := next (next h)
  have runAt := head (next (next fall))
  have bodyAt := next (next (next fall))
  have doneAt := head (after bodyAt)
  apply flag (head h)
  intro status hs
  apply step_at (head (next h))
  letI := m.program.toExecutable.labels
  have lab := Kraken.Labels.label!_of_label? (Image.resolve runAt)
  cases eq : b
  · simp only [op,Directive.interp,Instr.interp,Operation.interp, CondCode.interp,hs,eq, lab,
      Bool.not_false,↓reduceIte,Kraken.Effects.All]
    apply label runAt
    change m.program.drop _ = body ++ ([.label done] ++ tail) at bodyAt
    rw [← List.append_assoc] at bodyAt
    apply normal eq bodyAt
    intro flags
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.add_assoc]
    exact movePC (cont flags) (by omega)
  · simp only [op,Directive.interp,Instr.interp,Operation.interp, CondCode.interp,hs,eq,
      Bool.not_true,Bool.false_eq_true,↓reduceIte,Kraken.Effects.All]
    apply shortcut eq (tail := _ :: .label run :: (body ++ .label done :: tail)) fall
    intro flags
    apply step_at (head (next fall))
    have fin := Kraken.Labels.label!_of_label? (Image.resolve doneAt)
    simp only [op,Directive.interp,Instr.interp,Operation.interp,RelRegOrMem.interp,rel,
      ConstExpr.interp!,relative,Int64.ofBitVec_toBitVec,fin,Kraken.Effects.All]
    apply label doneAt
    simp only [Nat.add_assoc]
    exact movePC (cont flags) (by omega)

end LeanGen.X64.Preservation.Division
