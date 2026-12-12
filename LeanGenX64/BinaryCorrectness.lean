import LeanGenX64.Procedure
import LeanGen.Cde.Notation

/-! Arithmetic through the regular System V stack path. These kernels require
two input slots, a result slot and one padding word. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

namespace LeanGen.X64.Binary
open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack Std.ExtHashMap
open Frame

/-- The three wrapping arithmetic operations proved below. -/
inductive Operator where
  | add | sub | mul

/-- Reference arithmetic on Lean words. -/
def Operator.eval : Operator → UInt64 → UInt64 → UInt64
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)

private def Operator.instr : Operator → Directive
  | .add => Frame.op (.lea .rax ⟨some (.reg .rax), some ⟨.r12,.W8⟩, .int64 0⟩)
  | .sub => Frame.op (.sub (.reg .rax) (.reg .r12))
  | .mul => Frame.op (.imul none (.reg .rax) (.reg .r12))

variable {p : Program} [WellFormedLayout p] {k : Nat} {tail : Program} {t : MachineData}
    {post : MachineState → Prop} {a : Operator}

private theorem arithmetic (placed : p.drop k = a.instr :: tail)
    (cont : ∀ flags, Runs p (k+1)
      {t with regs.rax := a.eval t.regs.rax t.regs.r12, status := flags} post) :
    Runs p k t post := by
  cases a with
  | add =>
    apply step_at (head placed)
    simp only [Operator.instr, Directive.interp, Instr.interp, Operation.interp, MachineData.setReg,
      Reg64s.set, Reg64s.set64, Reg64s.get64, AddrExpr.interp, ConstExpr.interp!, BitVec.signed,
      BitVec.toAddressSize, Width.bits, Kraken.Effects.All]
    simp [BitVec.ofInt_add, BitVec.ofInt_toInt, BitVec.take, BitVec.extractLsb']
    exact cont t.status
  | sub =>
    apply step_at (head placed)
    simp only [Operator.instr, Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
      Reg64s.get, Reg.base, Reg.offset, Width.bits, BitVec.drop, BitVec.take,
      MachineData.set, MachineData.setReg, Reg64s.set, Reg64s.set64, Reg64s.get64, Kraken.Effects.All]
    have take (v : BitVec 64) : (v.extractLsb' 0 64).extractLsb' 0 64 = v := by simp [BitVec.extractLsb']
    simp only [take]
    apply cont
  | mul =>
    apply step_at (head placed)
    intro sf zf af pf
    simp only [Kraken.Effects.All, MachineData.setReg, Reg64s.set, Reg64s.set64, Reg64s.get,
      Reg64s.get64, Reg.base, Reg.offset, Reg.rax, Reg.r12, Width.bits, BitVec.drop, BitVec.take]
    simp [BitVec.extractLsb']
    apply cont

private theorem slots (r : BitVec 64) (R : DataMem → Prop) :
    Reserve 32 r ⋆ R =
      Owned 8 (r-32) ⋆ (Owned 8 (r-32+8) ⋆ (Owned 8 (r-32+16) ⋆ (Owned 8 (r-32+24) ⋆ R))) := by
  unfold Reserve
  rw [Owned.split 24 8 _ (by decide), Owned.split 16 8 _ (by decide),
    Owned.split 8 8 _ (by decide)]
  simp only [sep_assoc]
  rfl

private def work (a : Operator) : Program :=
  [store .rdi .rsp 0, store .rsi .rsp 8, load .rax .rsp 0, load .r12 .rsp 8,
    a.instr, store .rax .rsp 16, load .rdi .rsp 16]

private theorem work_correct {r : BitVec 64} {R : DataMem → Prop}
    (placed : p.drop k = work a ++ tail) (sp : t.regs.rsp.toBitVec = r - 32)
    (mem : t.dmem =⋆ Reserve 32 r ⋆ R)
    (cont : ∀ u : MachineData, u.regs.rbp = t.regs.rbp → u.regs.rbx = t.regs.rbx →
      u.df = t.df → u.regs.rdi = a.eval t.regs.rdi t.regs.rsi →
      (u.dmem =⋆ Reserve 32 r ⋆ R) → Runs p (k+7) u post) :
    Runs p k t post := by
  rw [slots] at mem
  have off0 : t.regs.get64 .rsp + (0 : Int64).toBitVec = r - 32 := by
    change t.regs.rsp.toBitVec + 0 = _
    exact (BitVec.add_zero _).trans sp
  have off8 : t.regs.get64 .rsp + (8 : Int64).toBitVec = r - 32 + 8 := congrArg (· + 8) sp
  have off16 : t.regs.get64 .rsp + (16 : Int64).toBitVec = r - 32 + 16 := congrArg (· + 16) sp
  simp only [work, List.cons_append, List.nil_append] at placed
  refine write placed off0 mem ?_
  intro m hm
  rw [sep_comm_l] at hm
  have h := next placed
  refine write h off8 hm ?_
  intro m hm
  rw [sep_comm_l] at hm
  have h := next h
  refine read (x := t.regs.rdi) h off0 hm ?_
  rw [sep_comm_l] at hm
  have h := next h
  refine read (x := t.regs.rsi) h off8 hm ?_
  have h := next h
  refine arithmetic h ?_
  intro flags
  rw [← sep_assoc, sep_comm_l, sep_assoc _ _ (Owned 8 _ ⋆ R)] at hm
  have h := next h
  refine write h off16 hm ?_
  intro m hm
  refine read (x := a.eval t.regs.rdi t.regs.rsi) (next h) off16 hm ?_
  refine cont _ rfl rfl rfl rfl ?_
  rw [slots]
  have z := Owned.intro hm (Int.toBytes_length _ _)
  rw [← sep_assoc _ _ (Owned 8 _ ⋆ R)] at z
  rw [sep_comm_l, sep_assoc, sep_comm_l] at z
  have x := Owned.intro z (Int.toBytes_length _ _)
  rw [sep_comm_l] at x
  have y := Owned.intro x (Int.toBytes_length _ _)
  rw [sep_comm_l] at y
  exact y

open scoped LeanGen.Cde

/-- Two-word kernels always go through the general stack builder. -/
def Operator.kernel : Operator → CdeTop.Kernel [.base .u64, .base .u64] .u64
  | .add => .of fun C => C.argBase "x" fun x => C.argBase "y" fun y =>
      C.procBody <| cde { return x + y }
  | .sub => .of fun C => C.argBase "x" fun x => C.argBase "y" fun y =>
      C.procBody <| cde { return x - y }
  | .mul => .of fun C => C.argBase "x" fun x => C.argBase "y" fun y =>
      C.procBody <| cde { return x * y }

theorem Operator.eval_kernel (a : Operator) (x y : UInt64) :
    Semantics.evalKernel a.kernel (x,y) = .ok (a.eval x y) := by
  cases a <;> rfl'

private def shape (name : String) (a : Operator) : Program :=
  procedure name 2 32 (work a)

omit [WellFormedLayout p] in
private theorem emitted {name : String}
    (compiled : X64Cde.kernelProgram name a.kernel = .ok p) : p = shape name a := by
  obtain ⟨s,run,rfl⟩ := kernel_body compiled rfl
  have generated :
      ((do Build.load .arg0 (← (a.kernel generator.target).run) : Build Unit).run {name}).map
        (fun v => standalone name v.2) = .ok (shape name a) := by
    cases a <;> rfl'
  rw [run] at generated
  exact Except.ok.inj generated

/-- The caller supplies 72 bytes below the return address. The result is the
one from the semantic interpreter for all input values with wrapping arithmetic. -/
def Agrees (p : Program) (name : String)
    (fn : UInt64 × UInt64 → Except Semantics.Fault UInt64) : Prop :=
  ∃ h : name ∈ Kraken.Program.labels p, ∀ [WellFormedLayout p] (x y : UInt64)
    (R : DataMem → Prop) (ra : Int64),
    CallSpec p name ra
      (fun t => SysV.Call 72 R ra t ∧ t.regs.rdi = x ∧ t.regs.rsi = y)
      (fun t s => SysV.Ret 72 R ra t s ∧ fn (x,y) = .ok s.regs.rax) h

omit [WellFormedLayout p] in
/-- Both argument spills and the temporary result slot live in the 32-byte local frame. -/
theorem compileKernel_correct (a : Operator) {name : String}
    (compiled : X64Cde.kernelProgram name a.kernel = .ok p) :
    Agrees p name (Semantics.evalKernel a.kernel) := by
  obtain rfl := emitted compiled
  have member : name ∈ Kraken.Program.labels (shape name a) :=
    List.mem_filterMap.mpr ⟨.label name, List.mem_cons_self, rfl⟩
  refine ⟨member, ?_⟩
  intro layout x y R ra
  have found : (shape name a).findIdx? (·.isLabel name) = some 0 := by
    simp [shape, procedure, List.findIdx?_cons, Kraken.Directive.isLabel]
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? found]
  rintro t ⟨call,rfl,rfl⟩
  rw [a.eval_kernel]
  refine invoke (k := 0) (n := 2) (d := 32) (name := name) (body := work a)
    (tail := []) (x := 0) (y := 0) (R := R) (S := R) (result := Eq (a.eval t.regs.rdi t.regs.rsi))
    (by rw [List.append_nil]; rfl) (by decide) call ?_ ?_
  · intro m mem placed done
    refine work_correct placed (ready_sp 2 32 t 0 0 m) mem ?_
    intro u fp saved df value stack
    exact done u fp saved (df.trans call.2.1) value.symm stack
  · intro s restored value
    exact ⟨rfl, restored, congrArg Except.ok value⟩

def Operator.name : Operator → String
  | .add => "add_words"
  | .sub => "sub_words"
  | .mul => "mul_words"

/-- Each of the three kernels compiles and implements its arithmetic operation. -/
theorem compileKernel_spec (a : Operator) :
    ∃ code, X64Cde.kernelProgram a.name a.kernel = .ok code ∧
      Agrees code a.name (fun xs => .ok (a.eval xs.1 xs.2)) := by
  have generated : X64Cde.kernelProgram a.name a.kernel = .ok (shape a.name a) := by
    cases a <;> rfl'
  have source : Semantics.evalKernel a.kernel =
      (fun xs : UInt64 × UInt64 => .ok (a.eval xs.1 xs.2)) := by
    funext ⟨x,y⟩
    exact a.eval_kernel x y
  exact ⟨_, generated, source ▸ compileKernel_correct a generated⟩

end LeanGen.X64.Binary
