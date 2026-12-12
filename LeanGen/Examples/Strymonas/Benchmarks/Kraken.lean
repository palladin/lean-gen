import LeanGen.Kraken.Correctness
import LeanGen.Kraken.Counted
import LeanGen.Examples.Strymonas.Benchmarks.Correctness

/-! Agreement of the generated word-array reduction with its direct interpretation. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace LeanGen.Examples.Strymonas.Benchmarks.KrakenProof
open LeanGen.AArch64
open Kraken (WellFormedLayout)
open Std.ExtHashMap
open LeanGen.AArch64.scratch

/-- Reify the actual compiler output so that instruction selection and label
positions in the proof are checked independently by the Lean kernel. -/
def program : Program := by_elab
  match (KrakenCde.compileKernel "sum_squares_u64" (Kernel.sumOfSquaresProc 0)).map
      AArch64.Module.program with
  | .error msg => throwError msg
  | .ok p => return Lean.toExpr p

theorem compiled : (KrakenCde.compileKernel "sum_squares_u64" (Kernel.sumOfSquaresProc 0)).map
    AArch64.Module.program = .ok program := by rfl'

abbrev layout (base : Int64) : WellFormedLayout program where
  start := base
  instrSize _ := 4
  instrSize_pos _ := by decide
  no_overflow := by
    simp only [Kraken.Program.size, program, List.mapIdx_cons, List.mapIdx_nil,
      List.sum_cons, List.sum_nil, Kraken.Layout.size, List.getElem?_cons_succ,
      List.getElem?_cons_zero]
    decide
  unique_labels := by decide

private def step (a x : UInt64) := a + x * x

private theorem source (xs : Array UInt64) :
    Semantics.evalKernel (Kernel.sumOfSquaresProc 0) xs = .ok (xs.toList.foldl step 0) := by
  obtain ⟨ys, rfl⟩ : ∃ ys : List UInt64, ys.toArray = xs := ⟨xs.toList, by simp⟩
  with_unfolding_all
    change (if h : ys.toArray.size = ys.toArray.size then _ else _) = _
    rw [dite_eq_left rfl, List.toList_toArray]
    exact sumOfSquaresFrom_correct (k := .u64) ys 0

private structure Context where
  xs : Array UInt64
  ptr : UInt64
  rest : DataMem
  ra : Int64
  t : MachineData
  entry : arrayCall xs ptr rest 96 ra t
  fits : xs.size * 8 ≤ 2 ^ 64

namespace Context
private def fp (c : Context) := c.t.regs.SP - 16
private def sp (c : Context) := c.fp - 80
private def frame (c : Context) : Frame :=
  ⟨c.sp.toBitVec, 12, inputWords c.xs c.ptr c.rest, .empty, by decide⟩

private def registers (c : Context) : Reg64s :=
  { c.t.regs with X29 := c.fp, SP := c.sp }

private abbrev running (c : Context) := scratch c.registers

private def finish (c : Context) (acc : UInt64) (s : MachineState) : Prop :=
  s.pc = c.ra ∧ arrayReturn c.xs c.ptr c.rest 96 c.ra (.ok acc) c.t s.data

private structure Inv (c : Context) (w : Words) (i : Nat) (acc : UInt64) : Prop where
  size : w 0 = c.xs.size.toUInt64
  ptr : w 1 = c.ptr
  sum : w 2 = acc
  index : w 3 = i.toUInt64
  savedFP : w 10 = c.t.regs.X29
  savedLR : w 11 = c.t.regs.X30

private theorem stackAddr (c : Context) :
    c.sp.toBitVec = c.t.regs.SP.toBitVec - 96#64 := by
  simp only [sp, fp, UInt64.toBitVec_sub, BitVec.sub_sub]
  rfl

private theorem saveAddr (c : Context) :
    c.fp.toBitVec = wordAddr c.frame.start 10 := by
  change c.fp.toBitVec = (c.fp.toBitVec - 80#64) + 80#64
  rw [BitVec.sub_add_cancel]

private theorem alignment (c : Context) :
    c.t.regs.SP.toBitVec % 16#64 = 0#64 ∧ c.fp.toBitVec % 16#64 = 0#64 ∧
    c.sp.toBitVec % 16#64 = 0#64 := by
  have ha : c.t.regs.SP.toNat % 16 = 0 := c.entry.2.2.1
  simp only [stackAddr, fp, UInt64.toBitVec_sub]
  refine ⟨?_, ?_, ?_⟩
  all_goals apply BitVec.eq_of_toNat_eq
  all_goals simp [BitVec.toNat_sub]; omega

private theorem indirect (r : Reg64s) : Reaches.Aligned r .X10 := fun h => nomatch h

private theorem idx (c : Context) {i : Nat} (hi : i ≤ c.xs.size) :
    i.toUInt64.toNat = i := by
  apply UInt64.toNat_ofNat_of_lt'
  have := c.fits
  change i < 2 ^ 64
  omega

private theorem read (c : Context) {w : Words} {i : Nat} {acc : UInt64}
    (hi : i < c.xs.size) (inv : c.Inv w i acc) {m : DataMem} (hm : c.frame.holds w m) :
    Mem.loadInt m (wordAddr (w 1).toBitVec (w 3).toNat + 0#64) 8 =
      some (Int.ofBytes c.xs[i].toBytes) := by
  rw [BitVec.add_zero, inv.ptr, inv.index, c.idx (Nat.le_of_lt hi)]
  unfold Frame.holds at hm
  change m =⋆ cells c.frame.start w 12 ⋆
    (cells c.ptr.toBitVec (fun j => c.xs[j]?.getD 0) c.xs.size ⋆ Eq c.rest) at hm
  rw [sep_comm_l] at hm
  simpa [hi] using (cells_load_store hi hm).1

variable [WellFormedLayout program]

private theorem leave (c : Context) {w : Words} {i : Nat} {acc : UInt64}
    (inv : c.Inv w i acc) (a b : UInt64) (flags : StatusFlags) :
    Reaches program c.frame (c.finish acc) 41 (c.running a b) flags w := by
  refine Reaches.label (name := ".L_sum_squares_u64_1") rfl ?_
  refine Reaches.add .X10 .SP 16 rfl ?_
  refine Reaches.ldr .X9 .X10 0 2 rfl (indirect _) (of_decide_eq_true rfl)
    (BitVec.add_zero (wordAddr c.frame.start 2)) ?_
  refine Reaches.str .X9 .SP 72 9 rfl (Reaches.aligned_sp c.alignment.2.2)
    (of_decide_eq_true rfl) rfl ?_
  refine Reaches.ldr .X0 .SP 72 9 rfl (Reaches.aligned_sp c.alignment.2.2)
    (of_decide_eq_true rfl) rfl ?_
  refine Reaches.add .SP .X29 0 rfl ?_
  change Reaches program c.frame (c.finish acc) 47
    { c.running (w 2) (c.sp + 16) with X0 := w 2, SP := c.fp + 0 } flags (w.set 9 (w 2))
  rw [UInt64.add_zero]
  refine Reaches.pop 10 rfl (Reaches.aligned_sp c.alignment.2.1)
    (of_decide_eq_true rfl) c.saveAddr ?_
  refine Reaches.ret c.ra rfl ?_ ?_
  · change (w 11).toBitVec = _
    rw [inv.savedLR]
    exact c.entry.2.2.2.1
  intro m hm
  refine ⟨rfl, congrArg Except.ok inv.sum.symm, ?_, ?_, ?_⟩
  · change (c.fp + 16).toBitVec = c.t.regs.SP.toBitVec
    rw [fp, UInt64.sub_add_cancel]
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, inv.savedFP⟩
  · have h := cells_owned (n := 12) (by decide) hm
    change m =⋆ Kraken.Stack.Owned 96 c.sp.toBitVec ⋆ c.frame.caller at h
    rw [c.stackAddr] at h
    exact h

private theorem body (c : Context) {w : Words} {i : Nat} {acc : UInt64}
    (hi : i < c.xs.size) (inv : c.Inv w i acc) (a b : UInt64) (flags : StatusFlags)
    (post : MachineState → Prop)
    (next : ∀ w', c.Inv w' (i+1) (step acc c.xs[i]) → ∀ a' b',
      Reaches program c.frame post 11 (c.running a' b') flags w') :
    Reaches program c.frame post 16 (c.running a b) flags w := by
  refine Reaches.ldr .X9 .SP 8 1 rfl (Reaches.aligned_sp c.alignment.2.2)
    (of_decide_eq_true rfl) rfl ?_
  refine Reaches.ldr .X10 .SP 24 3 rfl (Reaches.aligned_sp c.alignment.2.2)
    (of_decide_eq_true rfl) rfl ?_
  refine Reaches.scaled .X9 .X9 .X10 rfl ?_
  refine Reaches.str .X9 .SP 32 4 rfl (Reaches.aligned_sp c.alignment.2.2)
    (of_decide_eq_true rfl) rfl ?_
  refine Reaches.ldr .X10 .SP 32 4 rfl (Reaches.aligned_sp c.alignment.2.2)
    (of_decide_eq_true rfl) rfl ?_
  simp only [x9, x10, set9, set10]
  let addr := UInt64.ofBitVec (wordAddr (w 1).toBitVec (w 3).toNat)
  let w₄ := w.set 4 addr
  change Reaches program c.frame post 21 (c.running addr addr) flags w₄
  have inv₄ : c.Inv w₄ i acc :=
    ⟨inv.size, inv.ptr, inv.sum, inv.index, inv.savedFP, inv.savedLR⟩
  refine Reaches.load .X9 .X10 0 c.xs[i] rfl (indirect _) (fun _ hm => c.read hi inv₄ hm) ?_
  refine Reaches.str .X9 .SP 40 5 rfl (Reaches.aligned_sp c.alignment.2.2)
    (of_decide_eq_true rfl) rfl ?_
  refine Reaches.add .X10 .SP 16 rfl ?_
  refine Reaches.ldr .X9 .X10 0 2 rfl (indirect _) (of_decide_eq_true rfl)
    (BitVec.add_zero (wordAddr c.frame.start 2)) ?_
  refine Reaches.str .X9 .SP 48 6 rfl (Reaches.aligned_sp c.alignment.2.2)
    (of_decide_eq_true rfl) rfl ?_
  simp only [x9, set9, getSp, set10sp]
  let w₆ := (w₄.set 5 c.xs[i]).set 6 (w 2)
  change Reaches program c.frame post 26 (c.running (w 2) (c.sp + 16)) flags w₆
  refine Reaches.ldr .X9 .SP 40 5 rfl (Reaches.aligned_sp c.alignment.2.2)
    (of_decide_eq_true rfl) rfl ?_
  refine Reaches.ldr .X10 .SP 40 5 rfl (Reaches.aligned_sp c.alignment.2.2)
    (of_decide_eq_true rfl) rfl ?_
  refine Reaches.mul .X9 .X9 .X10 rfl ?_
  refine Reaches.str .X9 .SP 56 7 rfl (Reaches.aligned_sp c.alignment.2.2)
    (of_decide_eq_true rfl) rfl ?_
  simp only [x9, x10, set9, set10]
  let sq := c.xs[i] * c.xs[i]
  let w₇ := w₆.set 7 sq
  change Reaches program c.frame post 30 (c.running sq c.xs[i]) flags w₇
  refine Reaches.ldr .X9 .SP 48 6 rfl (Reaches.aligned_sp c.alignment.2.2)
    (of_decide_eq_true rfl) rfl ?_
  refine Reaches.ldr .X10 .SP 56 7 rfl (Reaches.aligned_sp c.alignment.2.2)
    (of_decide_eq_true rfl) rfl ?_
  refine Reaches.plus .X9 .X9 .X10 rfl ?_
  refine Reaches.str .X9 .SP 64 8 rfl (Reaches.aligned_sp c.alignment.2.2)
    (of_decide_eq_true rfl) rfl ?_
  simp only [x9, x10, set9, set10]
  let total := w 2 + sq
  let w₈ := w₇.set 8 total
  change Reaches program c.frame post 34 (c.running total sq) flags w₈
  refine Reaches.add .X10 .SP 16 rfl ?_
  refine Reaches.ldr .X9 .SP 64 8 rfl (Reaches.aligned_sp c.alignment.2.2)
    (of_decide_eq_true rfl) rfl ?_
  refine Reaches.str .X9 .X10 0 2 rfl (indirect _) (of_decide_eq_true rfl)
    (BitVec.add_zero (wordAddr c.frame.start 2)) ?_
  refine Reaches.ldr .X9 .SP 24 3 rfl (Reaches.aligned_sp c.alignment.2.2)
    (of_decide_eq_true rfl) rfl ?_
  refine Reaches.add .X9 .X9 1 rfl ?_
  refine Reaches.str .X9 .SP 24 3 rfl (Reaches.aligned_sp c.alignment.2.2)
    (of_decide_eq_true rfl) rfl ?_
  refine Reaches.jump ".L_sum_squares_u64_0" 11 rfl rfl ?_
  simp only [x9, x9sp, set9, getSp, set10sp, set9sp]
  refine next _ ?_ (w 3 + 1) (c.sp + 16)
  refine ⟨inv.size, inv.ptr, ?_, ?_, inv.savedFP, inv.savedLR⟩
  · change w 2 + c.xs[i] * c.xs[i] = _
    rw [inv.sum]
    rfl
  · change w 3 + 1 = UInt64.ofNat (i + 1)
    rw [inv.index, UInt64.ofNat_add]
    rfl

omit [WellFormedLayout program] in
private theorem header :
    Counted program 11 41 3 ".L_sum_squares_u64_0" ".L_sum_squares_u64_1" :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- At the loop head, folding the unprocessed suffix into the accumulator
still yields the original result. -/
private theorem loop (c : Context) {w : Words} (initial : c.Inv w 0 0)
    (a b : UInt64) (flags : StatusFlags) :
    Reaches program c.frame (c.finish (c.xs.toList.foldl step 0))
      11 (c.running a b) flags w := by
  let total := c.xs.toList.foldl step 0
  let I := fun i w => ∃ acc, c.Inv w i acc ∧ (c.xs.toList.drop i).foldl step acc = total
  refine header.run c.xs.size c.registers (fun _ => c.frame) (c.finish total) I
    ?_ c.alignment.2.2 (fun _ => ⟨rfl, of_decide_eq_true rfl⟩) ?_ ?_ ?_
    (Nat.zero_le _) ⟨0, initial, rfl⟩ a b flags
  · have := c.fits
    change c.xs.size < 2 ^ 64
    omega
  · rintro _ _ ⟨_, inv, _⟩
    exact ⟨inv.size, inv.index⟩
  · rintro i w hi ⟨acc, inv, rest⟩ a b t next
    rw [List.drop_eq_getElem_cons (by simpa using hi), Array.getElem_toList, List.foldl_cons] at rest
    refine c.body hi inv a b t _ ?_
    exact fun w' inv' a' b' => next w' ⟨_, inv', rest⟩ a' b' t
  · rintro w ⟨acc, inv, rest⟩ a b t
    simp only [List.drop_eq_nil_of_le (show c.xs.toList.length ≤ c.xs.size by simp),
      List.foldl_nil] at rest
    subst acc
    exact c.leave inv a b t

private theorem start (c : Context) (w : Words) :
    Reaches program c.frame (c.finish (c.xs.toList.foldl step 0))
      0 c.t.regs c.t.status w := by
  refine Reaches.label (name := "sum_squares_u64") rfl ?_
  refine Reaches.push 10 rfl (Reaches.aligned_sp c.alignment.1)
    (of_decide_eq_true rfl) c.saveAddr ?_
  refine Reaches.add .X29 .SP 0 rfl ?_
  change Reaches program c.frame (c.finish (c.xs.toList.foldl step 0)) 3
    { c.t.regs with SP := c.fp, X29 := c.fp + 0 } c.t.status
    ((w.set 10 c.t.regs.X29).set 11 c.t.regs.X30)
  rw [UInt64.add_zero]
  refine Reaches.sub .SP .SP 80 rfl ?_
  refine Reaches.str .X0 .SP 0 0 rfl (Reaches.aligned_sp c.alignment.2.2)
    (of_decide_eq_true rfl) rfl ?_
  refine Reaches.str .X1 .SP 8 1 rfl (Reaches.aligned_sp c.alignment.2.2)
    (of_decide_eq_true rfl) rfl ?_
  refine Reaches.add .X10 .SP 16 rfl ?_
  refine Reaches.zero .X9 rfl ?_
  refine Reaches.str .X9 .X10 0 2 rfl (indirect _) (of_decide_eq_true rfl)
    (BitVec.add_zero (wordAddr c.frame.start 2)) ?_
  refine Reaches.zero .X9 rfl ?_
  refine Reaches.str .X9 .SP 24 3 rfl (Reaches.aligned_sp c.alignment.2.2)
    (of_decide_eq_true rfl) rfl ?_
  refine c.loop ?_ 0 (c.sp + 16) c.t.status
  exact ⟨c.entry.1, c.entry.2.1, rfl, rfl, rfl, rfl⟩

end Context

/-- Under the calling convention, the emitted program returns precisely the
direct interpreter's result for every input array that fits in memory. -/
theorem sumOfSquares_kernel_correct :
    ArrayKernelCorrect (Kernel.sumOfSquaresProc 0) "sum_squares_u64" 96 := by
  refine ⟨program, compiled, by decide, ?_⟩
  intro placement ra xs ptr rest fits
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? (k := 0) rfl]
  intro t ht
  let c : Context := ⟨xs, ptr, rest, ra, t, ht, fits⟩
  have h := c.entry.2.2.2.2
  change c.t.dmem =⋆ Kraken.Stack.Owned (12 * 8)
    (c.t.regs.SP.toBitVec - 96#64) ⋆ c.frame.caller at h
  rw [← c.stackAddr] at h
  obtain ⟨w, hm⟩ := cells_of_owned (n := 12) (by decide) h
  rw [source]
  exact c.start w c.t.dmem hm

/-- Composing compiler correctness with the source proof yields the ordinary
Lean specification at the machine return point. -/
theorem sumOfSquares_machine_spec :
    ArrayAgrees program "sum_squares_u64" 96
      (fun xs => .ok (Spec.sumOfSquares xs.toList)) := by
  obtain ⟨p, hp, agrees⟩ := sumOfSquares_kernel_correct
  rw [compiled] at hp
  cases hp
  have result : Semantics.evalKernel (Kernel.sumOfSquaresProc 0) =
      fun xs => .ok (Spec.sumOfSquares xs.toList) := by
    funext xs
    rw [source, Spec.sumOfSquares, List.foldl_map]
    rfl
  rw [result] at agrees
  exact agrees

end LeanGen.Examples.Strymonas.Benchmarks.KrakenProof
