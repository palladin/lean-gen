import LeanGen.Kraken.KernelPreservation
import LeanGen.Kraken.Mutable
import LeanGen.Kraken.Counted
import LeanGenTests.Fixtures.Memory.Correctness

/-! Machine-level correctness of the record and in-place array examples. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace LeanGenTests.Fixtures.Memory.KrakenProof
open LeanGen
open LeanGen.AArch64
open Kraken (WellFormedLayout)
open Std.ExtHashMap
open LeanGen.AArch64.scratch

/-- The nested field update and its alias have the same result as the ordinary Lean function. -/
theorem particleMoment_machine_spec :
    ∃ fs, AArch64Cde.compileKernel "particle_moment" Kernel.particleMomentProc = .ok fs ∧
      Preservation.Agrees (ps := [.base .u32, .base .u32, .base .f32]) (k := .f32)
        "particle_moment" fs (fun args => .ok (Spec.particleMoment args.1 args.2.1 args.2.2)) := by
  have success : (AArch64Cde.compileKernel "particle_moment" Kernel.particleMomentProc).isOk := by
    rfl'
  cases h : AArch64Cde.compileKernel "particle_moment" Kernel.particleMomentProc with
  | error msg => rw [h] at success; contradiction
  | ok fs =>
    exact ⟨fs, rfl, compileKernel_spec Kernel.particleMomentProc
      (fun args => Spec.particleMoment args.1 args.2.1 args.2.2) h particleMoment_correct⟩

/-- Reify the actual compiler output so that instruction selection and label
positions in the proof are checked independently by the Lean kernel. -/
def program : Program := by_elab
  match (AArch64Cde.compileMutArray "square_in_place" Kernel.squareInPlace).map
      Native.Function.code with
  | .error msg => throwError msg
  | .ok p => return Lean.toExpr p

theorem compiled : (AArch64Cde.compileMutArray "square_in_place" Kernel.squareInPlace).map
    Native.Function.code = .ok program := by rfl'

abbrev layout (base : Int64) : WellFormedLayout program :=
  (CodeLayout.checked_map compiled AArch64Cde.compileMutArray_layout).code.layout base

private def square (x : UInt32) := x * x

private structure Context where
  xs : Array UInt32
  ptr : UInt64
  rest : DataMem
  ra : Int64
  t : MachineData
  entry : mutCall xs ptr rest 80 ra t
  fits : xs.size * 4 ≤ 2 ^ 64

namespace Context
private def fp (c : Context) := c.t.regs.SP - 16
private def sp (c : Context) := c.fp - 64
private def frame (c : Context) (i : Nat) : Frame :=
  ⟨c.sp.toBitVec, 10, buffer32 (mapPrefix square c.xs i) c.ptr c.rest, .empty, by decide⟩

private def registers (c : Context) : Reg64s :=
  { c.t.regs with X29 := c.fp, SP := c.sp }

private abbrev running (c : Context) := scratch c.registers

private def finish (c : Context) (s : MachineState) : Prop :=
  s.pc = c.ra ∧ mutReturn c.ptr c.rest 80 c.ra (Semantics.runMutArray Kernel.squareInPlace c.xs)
    c.t s.data

private structure Inv (c : Context) (i : Nat) (w : Words) : Prop where
  size : w 0 = c.xs.size.toUInt64
  ptr : w 1 = c.ptr
  index : w 2 = i.toUInt64
  savedFP : w 8 = c.t.regs.X29
  savedLR : w 9 = c.t.regs.X30

private theorem stackAddr (c : Context) :
    c.sp.toBitVec = c.t.regs.SP.toBitVec - 80#64 := by
  simp only [sp, fp, UInt64.toBitVec_sub, BitVec.sub_sub]
  rfl

private theorem saveAddr (c : Context) :
    c.fp.toBitVec = wordAddr c.sp.toBitVec 8 := by
  change c.fp.toBitVec = (c.fp.toBitVec - 64#64) + 64#64
  rw [BitVec.sub_add_cancel]

private theorem alignment (c : Context) :
    c.t.regs.SP.toBitVec % 16#64 = 0#64 ∧ c.fp.toBitVec % 16#64 = 0#64 ∧
    c.sp.toBitVec % 16#64 = 0#64 := by
  have ha : c.t.regs.SP.toNat % 16 = 0 := c.entry.2.2.1
  simp only [stackAddr, fp, UInt64.toBitVec_sub]
  refine ⟨?_, ?_, ?_⟩
  all_goals apply BitVec.eq_of_toNat_eq
  all_goals simp [BitVec.toNat_sub]; omega

private theorem update (c : Context) {w : Words} {i : Nat} (hi : i < c.xs.size)
    (inv : c.Inv i w) {m : DataMem} (hm : (c.frame i).holds w m) :
    let addr := wordAddr32 (w 1).toBitVec (w 2).toNat
    Mem.loadInt m addr 4 = some (Int.ofBytes c.xs[i].toBytes) ∧
    (c.frame (i+1)).holds w (Mem.storeInt m addr 4 (square c.xs[i]).toBitVec.toInt) := by
  have fit : i < UInt64.size := by
    have := c.fits
    change i < 2 ^ 64
    omega
  rw [inv.ptr, inv.index, show i.toUInt64.toNat = i from UInt64.toNat_ofNat_of_lt' fit]
  exact mapPrefix_step hi c.fits hm

private theorem header :
    Counted program 8 36 2 ".L_square_in_place_0" ".L_square_in_place_1" :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

variable [WellFormedLayout program]

private theorem leave (c : Context) {w : Words} (inv : c.Inv c.xs.size w)
    (a b : UInt64) (flags : StatusFlags) :
    Reaches program (c.frame c.xs.size) c.finish 36 (c.running a b) flags w := by
  refine Reaches.label (name := ".L_square_in_place_1") rfl ?_
  refine Reaches.ldr .X0 .SP 0 0 rfl (Reaches.aligned_sp c.alignment.2.2)
    (of_decide_eq_true rfl) rfl ?_
  refine Reaches.add .SP .X29 0 rfl ?_
  change Reaches program (c.frame c.xs.size) c.finish 39
    { c.running a b with X0 := w 0, SP := c.fp + 0 } flags w
  rw [UInt64.add_zero]
  refine Reaches.pop 8 rfl (Reaches.aligned_sp c.alignment.2.1)
    (of_decide_eq_true rfl) c.saveAddr ?_
  refine Reaches.ret c.ra rfl ?_ ?_
  · change (w 9).toBitVec = _
    rw [inv.savedLR]
    exact c.entry.2.2.2.1
  intro m hm
  refine ⟨rfl, c.xs.map square, ?_, ?_, ?_, ?_⟩
  · change Semantics.runMutArray Kernel.squareInPlace c.xs = .ok (w 0, c.xs.map square)
    rw [inv.size, squareInPlace_correct]
    rfl
  · change (c.fp + 16).toBitVec = c.t.regs.SP.toBitVec
    rw [fp, UInt64.sub_add_cancel]
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, inv.savedFP⟩
  · have h := cells_owned (n := 10) (by decide) hm
    change m =⋆ Kraken.Stack.Owned 80 c.sp.toBitVec ⋆
      buffer32 (mapPrefix square c.xs c.xs.size) c.ptr c.rest at h
    rw [c.stackAddr, show mapPrefix square c.xs c.xs.size = (c.xs.map square).toList by
      unfold mapPrefix
      rw [← Array.length_toList, List.take_length, List.drop_length, List.append_nil, Array.toList_map]] at h
    exact h

private theorem body (c : Context) {i : Nat} {w : Words}
    (hi : i < c.xs.size) (inv : c.Inv i w) (a b : UInt64) (t : StatusFlags)
    (next : ∀ w', c.Inv (i+1) w' → ∀ a' b' t',
      Reaches program (c.frame (i+1)) c.finish 8 (c.running a' b') t' w') :
    Reaches program (c.frame i) c.finish 13 (c.running a b) t w := by
  refine Reaches.ldr .X9 .SP 8 1 rfl (Reaches.aligned_sp c.alignment.2.2)
    (of_decide_eq_true rfl) rfl ?_
  refine Reaches.ldr .X10 .SP 16 2 rfl (Reaches.aligned_sp c.alignment.2.2)
    (of_decide_eq_true rfl) rfl ?_
  refine Reaches.scaled32 .X9 .X9 .X10 rfl ?_
  refine Reaches.str .X9 .SP 24 3 rfl (Reaches.aligned_sp c.alignment.2.2)
    (of_decide_eq_true rfl) rfl ?_
  refine Reaches.ldr .X10 .SP 24 3 rfl (Reaches.aligned_sp c.alignment.2.2)
    (of_decide_eq_true rfl) rfl ?_
  simp only [x9, x10, set9, set10]
  let addr := UInt64.ofBitVec (wordAddr32 (w 1).toBitVec (w 2).toNat)
  let w₃ := w.set 3 addr
  change Reaches program (c.frame i) c.finish 18 (c.running addr addr) t w₃
  have inv₃ : c.Inv i w₃ := ⟨inv.size, inv.ptr, inv.index, inv.savedFP, inv.savedLR⟩
  refine Reaches.load32 c.xs[i] rfl (fun _ hm => (c.update hi inv₃ hm).1) ?_
  refine Reaches.str .X9 .SP 32 4 rfl (Reaches.aligned_sp c.alignment.2.2)
    (of_decide_eq_true rfl) rfl ?_
  refine Reaches.ldr .X9 .SP 8 1 rfl (Reaches.aligned_sp c.alignment.2.2)
    (of_decide_eq_true rfl) rfl ?_
  refine Reaches.ldr .X10 .SP 16 2 rfl (Reaches.aligned_sp c.alignment.2.2)
    (of_decide_eq_true rfl) rfl ?_
  refine Reaches.scaled32 .X9 .X9 .X10 rfl ?_
  refine Reaches.str .X9 .SP 40 5 rfl (Reaches.aligned_sp c.alignment.2.2)
    (of_decide_eq_true rfl) rfl ?_
  simp only [x9, x10, set9, set10]
  let x := c.xs[i].toUInt64
  let w₅ := (w₃.set 4 x).set 5 addr
  change Reaches program (c.frame i) c.finish 24 (c.running addr (w 2)) t w₅
  refine Reaches.ldr .X9 .SP 32 4 rfl (Reaches.aligned_sp c.alignment.2.2)
    (of_decide_eq_true rfl) rfl ?_
  refine Reaches.ldr .X10 .SP 32 4 rfl (Reaches.aligned_sp c.alignment.2.2)
    (of_decide_eq_true rfl) rfl ?_
  refine Reaches.mul .X9 .X9 .X10 rfl ?_
  simp only [x9, x10, set9, set10]
  change Reaches program (c.frame i) c.finish 27 (c.running (x*x) x) t w₅
  refine Reaches.narrow32 rfl ?_
  change Reaches program (c.frame i) c.finish 28 (c.running (x*x).toUInt32.toUInt64 x) t w₅
  rw [show (x*x).toUInt32 = square c.xs[i] by simp [x, square]]
  refine Reaches.str .X9 .SP 48 6 rfl (Reaches.aligned_sp c.alignment.2.2)
    (of_decide_eq_true rfl) rfl ?_
  refine Reaches.ldr .X10 .SP 40 5 rfl (Reaches.aligned_sp c.alignment.2.2)
    (of_decide_eq_true rfl) rfl ?_
  refine Reaches.ldr .X9 .SP 48 6 rfl (Reaches.aligned_sp c.alignment.2.2)
    (of_decide_eq_true rfl) rfl ?_
  simp only [x9, set9, set10]
  let y := (square c.xs[i]).toUInt64
  let w₆ := w₅.set 6 y
  change Reaches program (c.frame i) c.finish 31 (c.running y addr) t w₆
  have inv₆ : c.Inv i w₆ := ⟨inv.size, inv.ptr, inv.index, inv.savedFP, inv.savedLR⟩
  refine Reaches.store32 (c.frame (i+1)) c.xs[i] rfl ?_ ?_
  · intro m hm
    change Mem.loadInt m addr.toBitVec 4 = _ ∧
      (c.frame (i+1)).holds w₆ (Mem.storeInt m addr.toBitVec 4 y.toUInt32.toBitVec.toInt)
    rw [show y.toUInt32 = square c.xs[i] by simp [y]]
    exact c.update hi inv₆ hm
  refine Reaches.ldr .X9 .SP 16 2 rfl (Reaches.aligned_sp c.alignment.2.2)
    (of_decide_eq_true rfl) rfl ?_
  refine Reaches.add .X9 .X9 1 rfl ?_
  refine Reaches.str .X9 .SP 16 2 rfl (Reaches.aligned_sp c.alignment.2.2)
    (of_decide_eq_true rfl) rfl ?_
  refine Reaches.jump ".L_square_in_place_0" 8 rfl rfl ?_
  simp only [x9, x9sp, set9, set9sp]
  refine next _ ?_ (w 2 + 1) addr t
  refine ⟨inv.size, inv.ptr, ?_, inv.savedFP, inv.savedLR⟩
  change w 2 + 1 = UInt64.ofNat (i + 1)
  rw [inv.index, UInt64.ofNat_add]
  rfl

private theorem start (c : Context) (w : Words) :
    Reaches program (c.frame 0) c.finish 0 c.t.regs c.t.status w := by
  refine Reaches.label (name := "square_in_place") rfl ?_
  refine Reaches.push 8 rfl (Reaches.aligned_sp c.alignment.1)
    (of_decide_eq_true rfl) c.saveAddr ?_
  refine Reaches.add .X29 .SP 0 rfl ?_
  change Reaches program (c.frame 0) c.finish 3
    { c.t.regs with SP := c.fp, X29 := c.fp + 0 } c.t.status
    ((w.set 8 c.t.regs.X29).set 9 c.t.regs.X30)
  rw [UInt64.add_zero]
  refine Reaches.sub .SP .SP 64 rfl ?_
  refine Reaches.str .X0 .SP 0 0 rfl (Reaches.aligned_sp c.alignment.2.2)
    (of_decide_eq_true rfl) rfl ?_
  refine Reaches.str .X1 .SP 8 1 rfl (Reaches.aligned_sp c.alignment.2.2)
    (of_decide_eq_true rfl) rfl ?_
  refine Reaches.zero .X9 rfl ?_
  refine Reaches.str .X9 .SP 16 2 rfl (Reaches.aligned_sp c.alignment.2.2)
    (of_decide_eq_true rfl) rfl ?_
  refine header.run c.xs.size c.registers c.frame c.finish c.Inv
    ?_ c.alignment.2.2 (fun _ => ⟨rfl, of_decide_eq_true rfl⟩)
    (fun inv => ⟨inv.size, inv.index⟩) (fun hi inv => c.body hi inv)
    (fun inv => c.leave inv) (Nat.zero_le _) ?_ 0 c.t.regs.X10 c.t.status
  · have := c.fits
    change c.xs.size < 2 ^ 64
    omega
  · exact ⟨c.entry.1, c.entry.2.1, rfl, rfl, rfl⟩

end Context

/-- For every input the actual code returns the source length and overwrites
the caller's buffer with the source result, preserving all other caller memory. -/
theorem squareInPlace_kernel_correct :
    MutArrayKernelCorrect Kernel.squareInPlace "square_in_place" 80 := by
  refine ⟨program, compiled, by decide, ?_⟩
  intro placement ra xs ptr rest fits
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? (k := 0) rfl]
  intro t ht
  let c : Context := ⟨xs, ptr, rest, ra, t, ht, fits⟩
  have h := c.entry.2.2.2.2
  change c.t.dmem =⋆ Kraken.Stack.Owned (10 * 8)
    (c.t.regs.SP.toBitVec - 80#64) ⋆ (c.frame 0).caller at h
  rw [← c.stackAddr] at h
  obtain ⟨w, hm⟩ := cells_of_owned (n := 10) (by decide) h
  exact c.start w c.t.dmem hm

end LeanGenTests.Fixtures.Memory.KrakenProof
