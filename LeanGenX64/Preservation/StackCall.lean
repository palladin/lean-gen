import LeanGenX64.Preservation.Call
set_option autoImplicit false
namespace LeanGen.X64.Frame
open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack Std.ExtHashMap

variable {p : Program} [WellFormedLayout p] {k : Nat} {tail : Program}
    {d : Nat} {R : DataMem → Prop} {post : MachineState → Prop}

theorem push_zero {t : MachineData}
    (placed : p.drop k = op (.push (.imm (.int64 0))) :: tail)
    (fits : d + 8 ≤ 2^64) (mem : t.dmem =⋆ Reserve (d + 8) t.regs.rsp.toBitVec ⋆ R)
    (cont : ∀ m : DataMem, (m =⋆ Reserve d (t.regs.rsp.toBitVec - 8) ⋆
        (Cell (0 : BitVec 64) (t.regs.rsp.toBitVec - 8) ⋆ R)) →
        Runs p (k + 1) { t with regs.rsp := t.regs.rsp - 8, dmem := m } post) :
    Runs p k t post := by
  rw [split _ _ _ fits] at mem
  obtain ⟨bs, len, data⟩ := Owned.elim mem
  have load := Mem.loadInt_sep _ _ Width.W64.bytes _ _ data len (by decide)
  have out := Mem.storeInt_sep _ 8 bs _ _ ⟨data, len⟩ (0 : BitVec 64).toInt
  rw [sep_comm_l] at out
  apply step_at (head placed)
  simp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, ConstExpr.interp!, MachineData.store]
  have sp : t.regs.get64 .rsp - Width.W64.bytesv = t.regs.rsp.toBitVec - 8 := rfl
  change Mem.loadInt t.dmem (t.regs.rsp.toBitVec-8) Width.W64.bytes = _ at load
  simp only [sp, load, Kraken.Effects.All, Kraken.Effects.All_require_write_access]
  exact cont _ out

end LeanGen.X64.Frame

namespace LeanGen.X64.Preservation
open Kraken.X64.SysV Kraken.Stack Std.ExtHashMap
open Frame (Runs Cell head next)

variable {m : Image} {k n b : Nat} {tail : Program} {t : MachineData} {P : DataMem → Prop}

def highWord (n : Nat) (t : MachineData) := if n == 8 then t.regs.r11 else 0
def highArg (n : Nat) : _root_.Operand .W64 := if n == 8 then .reg .r11 else .imm (.int64 0)

def Stacked (n b : Nat) (P : DataMem → Prop) (t : MachineData) (ra : Int64) (q : MachineState) :=
  q.pc = ra ∧ q.data.regs = {t.regs with rsp := t.regs.rsp - 8 - 8} ∧ q.data.df = false ∧
  (q.data.dmem =⋆ Reserve b q.data.regs.rsp.toBitVec ⋆
    outgoing n q.data.regs.rsp.toBitVec t.regs.r10 (highWord n t) P)

theorem stack_args (over : ¬ n ≤ 6)
    (placed : m.program.drop k = Frame.op (.push (highArg n)) ::
      Frame.op (.push (.reg .r10)) :: tail)
    (fits : b+16 ≤ 2^64) (df : t.df = false)
    (mem : t.dmem =⋆ Reserve (b+16) t.regs.rsp.toBitVec ⋆ P) :
    Runs m.program k t (Stacked n b P t (m.pc (k+2))) := by
  have high : ∀ {post}, (∀ data : DataMem, (data =⋆ Reserve (b+8) (t.regs.rsp.toBitVec-8) ⋆
      (Cell (highWord n t).toBitVec (t.regs.rsp.toBitVec-8) ⋆ P)) →
      Runs m.program (k+1) {t with regs.rsp := t.regs.rsp-8, dmem := data} post) →
      Runs m.program k t post := by
    intro post cont
    unfold highWord at cont
    unfold highArg at placed
    split at placed <;> rename_i eq <;> simp only [eq,↓reduceIte] at cont
    · exact Frame.push (reg := .r11) (d := b+8) placed fits mem cont
    · exact Frame.push_zero (d := b+8) placed fits mem cont
  apply high
  intro data hm
  refine Frame.push (reg := .r10) (d := b) (next placed) (by omega) hm ?_
  intro data' store
  apply Eventually.done
  refine ⟨rfl,rfl,df,?_⟩
  rw [outgoing,ite_eq_right over]
  change data' =⋆ Reserve b (t.regs.rsp.toBitVec-8-8) ⋆
    (Cell _ _ ⋆ (Cell _ (t.regs.rsp.toBitVec-8-8+8) ⋆ P))
  rw [BitVec.sub_add_cancel]
  exact store

theorem release {x y : UInt64} (over : ¬ n ≤ 6) (sp : BitVec 64)
    (fits : b+16 ≤ 2^64) (data : DataMem)
    (mem : data =⋆ Reserve b (sp-8-8) ⋆ outgoing n (sp-8-8) x y P) :
    data =⋆ Reserve (b+16) sp ⋆ P := by
  rw [outgoing,ite_eq_right over,BitVec.sub_add_cancel,sep_comm_l] at mem
  have low := Owned.intro mem (Int.toBytes_length _ _)
  rw [← Frame.split _ _ _ (by omega)] at low
  rw [sep_comm_l] at low
  have high := Owned.intro low (Int.toBytes_length _ _)
  rw [← Frame.split _ _ _ fits] at high
  exact high

theorem cleanup {post : MachineState → Prop}
    (hd : m.program[k]? = some (Frame.op (.add (.reg .rsp) (.imm (.int64 16)))))
    (cont : ∀ flags, Runs m.program (k+1)
      {t with regs.rsp := t.regs.rsp+16,status := flags} post) :
    Runs m.program k t post := by
  apply step_at hd
  simp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp,RegOrMem.interp,
    Reg.rsp,get64_low,Reg64s.get64,ConstExpr.interp!, MachineData.set,Kraken.Effects.All]
  rw [BitVec.add_comm _ t.regs.rsp.toBitVec]
  apply cont

end LeanGen.X64.Preservation
