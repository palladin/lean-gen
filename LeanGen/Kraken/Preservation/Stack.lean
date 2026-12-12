import LeanGen.Kraken.Preservation.Forward
import LeanGen.Kraken.RuntimeCorrectness

/-! Procedure entry and return for any generated frame. The stores saving
the frame pointer and link register are part of the same disjoint stack
range as the local variables and spill slots. -/

set_option autoImplicit false
namespace LeanGen.AArch64
namespace Preservation

open Kraken (WellFormedLayout)
open Kraken.AArch64.AAPCS64
open Std.ExtHashMap

theorem at_head {p rest : Program} {k : Nat} {d : Directive} (h : p.drop k = d :: rest) :
    p[k]? = some d := by
  simpa using congrArg List.head? h

theorem after_head {p rest : Program} {k : Nat} {d : Directive} (h : p.drop k = d :: rest) :
    p.drop (k+1) = rest := by
  rw [← List.drop_drop, h]
  rfl

theorem shifted (n : Nat) :
    BitVec.ofInt 64 ((Int64.ofNat n).toInt <<< 12) = BitVec.ofNat 64 (n*4096) := by
  rw [Int.shiftLeft_eq, BitVec.ofInt_mul, Int64.toInt, BitVec.ofInt_toInt,
      Int64.toBitVec_ofNat', BitVec.ofNat_mul]
  rfl

section
variable {p : Program} [WellFormedLayout p] {f : Frame} {post : MachineState → Prop}
    {k : Nat} {r : Reg64s} {flags : StatusFlags} {w : Words}

theorem subPage (n : Nat)
    (hd : p[k]? = some (instr (.SUB_e .SP .SP (.imm ⟨.int64 (.ofNat n), .S12⟩))))
    (h : Reaches p f post (k+1) {r with SP := r.SP - UInt64.ofNat (n*4096)} flags w) :
    Reaches p f post k r flags w := by
  intro m hm
  apply step_at hd
  simp only [instr, Directive.interp, Instr.interp, Kraken.Effects.All, Operation.interp,
    ExtOrImmReg.interp, ConstExpr.interp!, MachineData.setRegOrSp, Reaches.regSp, shifted]
  exact h m hm

theorem adjust (n : Nat) {tail : Program} (hd : p.drop k = Build.adjustStack n ++ tail)
    (next : Reaches p f post (k + (Build.adjustStack n).length)
      {r with SP := r.SP - UInt64.ofNat n} flags w) : Reaches p f post k r flags w := by
  have delta : r.SP - UInt64.ofNat n =
      r.SP - UInt64.ofNat (n / 4096 * 4096) - UInt64.ofNat (n % 4096) := by
    apply UInt64.toBitVec_inj.mp
    simp only [UInt64.toBitVec_sub, UInt64.toBitVec_ofNat', BitVec.sub_sub, ← BitVec.ofNat_add]
    rw [Nat.mul_comm (n / 4096), Nat.div_add_mod]
  rw [delta] at next
  by_cases high : n ≥ 4096 <;> by_cases low : n % 4096 = 0 <;>
    simp only [Build.adjustStack, high, low, bne_iff_ne, ne_eq, not_true,
      ↓reduceIte, List.nil_append, List.cons_append, List.length_cons, List.length_nil,
      show UInt64.ofNat 0 = 0 from rfl, UInt64.sub_zero] at hd next
  · exact subPage _ (at_head hd) next
  · exact subPage _ (at_head hd) (Reaches.sub .SP .SP _ (at_head (after_head hd)) next)
  · have z : n / 4096 = 0 := by omega
    simpa [z] using next
  · have z : n / 4096 = 0 := by omega
    refine Reaches.sub .SP .SP _ (at_head hd) ?_
    simp only [z, Nat.zero_mul, show UInt64.ofNat 0 = 0 from rfl, UInt64.sub_zero] at next
    exact next
end

structure Activation where
  caller : DataMem → Prop
  ra : Int64
  initial : MachineData
  final : BuildState
  bound : final.size ≤ 32768
  index : Nat
  borrow : Borrow
  input : Words
  entry : Call (Build.frameBytes final + 16) (borrow.attach input caller) ra initial

namespace Activation
def capacity (c : Activation) := Build.frameBytes c.final / 8
def fp (c : Activation) := c.initial.regs.SP - 16
def sp (c : Activation) := c.fp - UInt64.ofNat (Build.frameBytes c.final)

def regs (c : Activation) : Reg64s := {c.initial.regs with X29 := c.fp, SP := c.sp}

def frame (c : Activation) : Frame :=
  ⟨c.sp.toBitVec, c.capacity + 2, c.caller, c.borrow, by
    have := c.bound
    simp only [capacity, Build.frameBytes]
    omega⟩

def storage (c : Activation) (w : Words) (d : MachineData) : Prop :=
  c.frame.holds w d.dmem ∧ w c.capacity = c.initial.regs.X29 ∧
  w (c.capacity+1) = c.initial.regs.X30

def inside (c : Activation) (d : MachineData) : Prop :=
  (∃ w, c.storage w d) ∧ d.regs.SP = c.sp ∧
    SavedRegs {c.initial with regs := c.regs} d

def start (c : Activation) (d : MachineData) : Prop :=
  (∃ w, c.storage w d) ∧ d.regs = c.regs ∧ d.status = c.initial.status

def withMemory (c : Activation) (R : DataMem → Prop) {k : Cde.Scalar} (x : k.denote) (q : MachineState) : Prop :=
  q.pc = c.ra ∧ Ret (Build.frameBytes c.final + 16) R c.ra c.initial q.data ∧
    Runtime.decode k q.data.regs.X0 = x

variable (c : Activation)

theorem bytes : c.capacity * 8 = Build.frameBytes c.final := by
  simp only [capacity, Build.frameBytes]
  omega

theorem space : c.final.size ≤ c.capacity * 8 ∧ c.capacity ≤ 4096 := by
  have := c.bound
  simp only [capacity, Build.frameBytes]
  omega

theorem offset : c.sp.toBitVec = c.initial.regs.SP.toBitVec -
    BitVec.ofNat 64 (Build.frameBytes c.final + 16) := by
  simp only [sp, fp, UInt64.toBitVec_sub, UInt64.toBitVec_ofNat', BitVec.sub_sub]
  rw [Nat.add_comm, BitVec.ofNat_add]
  rfl

theorem saveAddr : c.fp.toBitVec = wordAddr c.frame.start c.capacity := by
  simp only [wordAddr, frame, sp, UInt64.toBitVec_sub, UInt64.toBitVec_ofNat', bytes,
    BitVec.sub_add_cancel]

theorem alignment : c.initial.regs.SP.toBitVec % 16#64 = 0#64 ∧
    c.fp.toBitVec % 16#64 = 0#64 ∧ c.sp.toBitVec % 16#64 = 0#64 := by
  have ha : c.initial.regs.SP.toNat % 16 = 0 := c.entry.1
  simp only [offset, fp, UInt64.toBitVec_sub]
  refine ⟨?_, ?_, ?_⟩
  all_goals
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_sub, Build.frameBytes]
    omega

theorem attach_empty (w : Words) (R : DataMem → Prop) :
    Borrow.empty.attach w R = R := rfl

theorem enter (plain : c.borrow = .empty) : ∃ w, c.frame.holds w c.initial.dmem := by
  have h := c.entry.2.2
  unfold Kraken.AArch64.Stack.Reserve at h
  rw [← c.offset] at h
  have len : (c.capacity + 2)*8 = Build.frameBytes c.final + 16 := by have := c.bytes; omega
  rw [← len] at h
  rw [plain, attach_empty] at h
  obtain ⟨w, hw⟩ := cells_of_owned (n := c.capacity + 2) (by have := c.space; omega) h
  refine ⟨w, ?_⟩
  change _ =⋆ cells c.sp.toBitVec w (c.capacity + 2) ⋆ c.borrow.attach w c.caller
  rw [plain, attach_empty]
  exact hw

theorem leave {mem : DataMem} {w : Words} (hm : c.frame.holds w mem) :
    mem =⋆ Kraken.Stack.Reserve (Build.frameBytes c.final + 16) c.initial.regs.SP.toBitVec ⋆ c.borrow.attach w c.caller := by
  have len : (c.capacity + 2)*8 = Build.frameBytes c.final + 16 := by have := c.bytes; omega
  unfold Kraken.Stack.Reserve
  rw [← c.offset, ← len]
  exact cells_owned (w := w) (by have := c.space; omega) hm


variable {m : Image} {name : String} {k : Cde.Scalar} {tail : Program}

abbrev origin (c : Activation) (name : String) := c.index + (Build.prologue name c.final).length

def linked (c : Activation) (m : Image) (name : String) (k : Cde.Scalar) (tail : Program) :=
  m.program.drop c.index = (Build.finish name (.scalar k) c.final).code ++ tail

theorem suffix (h : c.linked m name k tail) :
    m.program.drop (c.origin name) = c.final.code.toList ++ (Build.epilogue ++ tail) := by
  rw [origin, ← List.drop_drop, h, Build.finish]
  simp only [List.append_assoc, List.drop_left]

theorem loaded (h : c.linked m name k tail) : Loaded m (c.origin name) c.final := by
  unfold Loaded
  rw [c.suffix h]
  exact List.prefix_append ..

theorem prologue (plain : c.borrow = .empty) (h : c.linked m name k tail) :
    Eventually m.step (At m (c.origin name) {name} c.start) (m.atPC c.index c.initial) := by
  obtain ⟨w, hw⟩ := c.enter plain
  let post := At m (c.origin name) {name} c.start
  suffices Reaches m.program c.frame post c.index c.initial.regs c.initial.status w from
    m.lift (this _ hw)
  have prog := h
  unfold linked Build.finish Build.prologue at prog
  simp only [List.append_assoc, List.cons_append, List.nil_append] at prog
  refine Reaches.label (name := name) (at_head prog) ?_
  refine Reaches.push c.capacity (at_head (after_head prog)) (Reaches.aligned_sp c.alignment.1)
    (Nat.lt_succ_self _) c.saveAddr ?_
  refine Reaches.add .X29 .SP 0 (at_head (after_head (after_head prog))) ?_
  refine adjust (Build.frameBytes c.final)
    (tail := c.final.code.toList ++ (Build.epilogue ++ tail)) (after_head (after_head (after_head prog))) ?_
  intro mem hm
  simp only [BitVec.add_zero]
  apply Eventually.done
  refine ⟨?_, ⟨_, hm, ?_, ?_⟩, rfl, rfl⟩
  · simp [Image.pc, origin, pos, Build.prologue, Nat.add_comm]
    congr 1
    omega
  · simp [Words.set]
  · simp [Words.set]

theorem epilogue_register (h : c.linked m name k tail) {x : k.denote} {d : MachineData}
    {w : Words} (hold : c.storage w d) (ready : c.inside d) (result : Runtime.decode k d.regs.X0 = x) :
    Eventually m.step (fun q => c.withMemory (c.borrow.attach w c.caller) (k := k) x q ∧
      q.data.regs.X0 = d.regs.X0) (m.atPC (pos (c.origin name) c.final) d) := by
  have prog : m.program.drop (pos (c.origin name) c.final) = Build.epilogue ++ tail := by
    rw [pos, ← List.drop_drop, c.suffix h, ← Array.length_toList, List.drop_left]
  obtain ⟨hw, savedFP, savedLR⟩ := hold
  have saved := ready.2.2
  have fpEq : d.regs.X29 = c.fp := saved.2.2.2.2.2.2.2.2.2.2
  suffices Reaches m.program c.frame (fun q => c.withMemory (c.borrow.attach w c.caller) (k := k) x q ∧
      q.data.regs.X0 = d.regs.X0)
      (pos (c.origin name) c.final) d.regs d.status w from m.lift (this _ hw)
  unfold Build.epilogue at prog
  simp only [List.cons_append, List.nil_append] at prog
  refine Reaches.add .SP .X29 0 (at_head prog) ?_
  simp only [BitVec.add_zero,
    show d.regs.getRegOrSp64 RegOrSp.X29.base = c.fp.toBitVec from congrArg UInt64.toBitVec fpEq]
  refine Reaches.pop c.capacity (at_head (after_head prog)) (Reaches.aligned_sp c.alignment.2.1)
    (Nat.lt_succ_self _) c.saveAddr ?_
  rw [savedFP, savedLR]
  refine Reaches.ret c.ra (at_head (after_head (after_head prog))) c.entry.2.1 ?_
  intro mem hm
  refine ⟨⟨rfl, ⟨?_, ?_, c.leave hm⟩, result⟩,rfl⟩
  · exact congrArg UInt64.toBitVec (UInt64.sub_add_cancel _ 16)
  · obtain ⟨a,b,c,d,e,f,g,h,i,j,_⟩ := saved
    exact ⟨a,b,c,d,e,f,g,h,i,j,rfl⟩


theorem epilogue (h : c.linked m name k tail) {x : k.denote} {d : MachineData}
    {w : Words} (hold : c.storage w d) (ready : c.inside d) (result : Runtime.decode k d.regs.X0 = x) :
    Eventually m.step (c.withMemory (c.borrow.attach w c.caller) (k := k) x) (m.atPC (pos (c.origin name) c.final) d) := by
  exact eventually_weaken _ _ _ _ (fun _ h => h.1) (c.epilogue_register h hold ready result)

/-- Machine-level procedure composition. This includes a real return for
success, a transfer to abort for a fault, and all finite execution prefixes
in the divergent case. -/
theorem call (plain : c.borrow = .empty) (h : c.linked m name k tail) {source : Except Semantics.Fault k.denote}
    (body : Simulates m (c.origin name) {name} c.final source c.start
      (fun x d => c.inside d ∧ Runtime.decode k d.regs.X0 = x)) :
    Observes m source (c.withMemory c.caller (k := k)) (m.atPC c.index c.initial) := by
  apply Observes.before (c.prologue plain h)
  intro q hq
  apply (body.post hq).after
  intro x r hr
  apply At.cases hr
  intro d hd
  obtain ⟨w,hw⟩ := hd.1.1
  have final := c.epilogue h hw hd.1 hd.2
  rw [plain, attach_empty] at final
  exact final

end Activation

end Preservation
end LeanGen.AArch64
