import LeanGen.Examples.Strymonas.Benchmarks.Correctness
import LeanGen.LLVMCde
import LeanGen.LLVM.CountedFold
import LeanGen.Semantics.Proc
import Std.Data.HashMap.Lemmas

/-! Source-to-IR preservation of the 64-bit sum-of-squares loop. -/

set_option autoImplicit false

namespace LeanGen.Examples.Strymonas.Benchmarks
open LLVM
open Lean.IR (Arg FnBody IRType)
open LLVM.Eval (Frame Value Memory)

set_option maxRecDepth 8192

private def word : NativeType := .scalar .u64
private def var (n : Nat) : Arg := .var ⟨n⟩

private def prim (v op : Nat) (t : IRType) (args : Array Nat) (k : FnBody) : FnBody :=
  .vdecl ⟨v⟩ t (.fap (primName `sum_squares_u64 op) (args.map var)) k

private def exitBlock : FnBody := prim 16 10 .uint64 #[3] (.ret (var 16))

private def headerBlock : FnBody :=
  let back := FnBody.jmp ⟨1⟩ #[var 15]
  let increment := FnBody.vdecl ⟨14⟩ .usize (.lit (.num 1)) (prim 15 9 .usize #[6, 14] back)
  let body := prim 8 3 .object #[1, 6] <| prim 9 4 .uint64 #[8] <| prim 10 5 .uint64 #[3] <|
    prim 11 6 .uint64 #[9, 9] <| prim 12 7 .uint64 #[10, 11] <| prim 13 8 .void #[3, 12] increment
  prim 7 2 .uint8 #[6, 0] (.case ``Bool ⟨7⟩ .uint8
    #[.ctor ⟨``Bool.false, 0, 0, 0, 0⟩ (.jmp ⟨0⟩ #[]), .default body])

private def entryBlock (initial : Nat) : FnBody :=
  prim 3 0 .object #[] <| .vdecl ⟨2⟩ .uint64 (.lit (.num initial)) <|
    prim 4 1 .void #[3, 2] <| .vdecl ⟨5⟩ .usize (.lit (.num 0)) <|
    .jdecl ⟨0⟩ #[] exitBlock <| .jdecl ⟨1⟩ #[⟨⟨6⟩, false, .usize⟩] headerBlock (.jmp ⟨1⟩ #[var 5])

private def loopFunction (initial : Nat) : LLVM.Function :=
  { decl := .fdecl `sum_squares_u64 #[⟨⟨0⟩, false, .usize⟩, ⟨⟨1⟩, false, .object⟩] .uint64
      (entryBlock initial) ⟨none, 2, 17⟩
    signature := ⟨#[.size, .ptr], word⟩
    primitives := #[.alloc word 1, .store word, .cmp .ult .size, .offset word, .load word,
      .load word, .binary .mul word, .binary .add word, .store word, .binary .add .size, .load word] }

private theorem compile_loop (initial : UInt64) :
    LLVMCde.compileArray .u64 .u64 "sum_squares_u64" (Kernel.sumOfSquaresFrom LLVMCde.backend initial) =
      .ok (loopFunction initial.toNat) := by
  rw [← Cde.Scalar.toBits_u64 initial]
  cbv

private theorem compile_proc (initial : UInt64) :
    LLVMCde.compileKernel "sum_squares_u64" (Kernel.sumOfSquaresProc initial) = .ok #[loopFunction initial.toNat] := by
  rw [← Cde.Scalar.toBits_u64 initial]
  cbv

private theorem source_proc (initial : UInt64) (xs : List UInt64) :
    (Semantics.runKernel "sum_squares_u64" (Kernel.sumOfSquaresProc initial)).map (fun f => f xs.toArray) =
      .ok (.ok (xs.foldl (fun a x => a + x * x) initial)) := by
  unfold Semantics.runKernel
  rw [Semantics.runProc_of_linked (name := "sum_squares_u64")
    (p := fun C => Kernel.sumOfSquaresProc initial C) (linked := by rfl') (named := by rfl')]
  with_unfolding_all
    apply congrArg Except.ok
    change (if h : xs.toArray.size = xs.toArray.size then _ else _) = _
    rw [dite_eq_left rfl]
    exact sumOfSquaresFrom_correct (k := .u64) xs initial

private def input (xs : List UInt64) : Eval.Allocation :=
  .uint64Input xs.toArray

private def liveMemory (xs : List UInt64) (acc : UInt64) : Memory :=
  #[input xs, ⟨word, #[some (.word acc.toNat)], true⟩]

private abbrev Scratch := Fin 9 → Option Value

private def atEntry (initial n : Nat) : Frame :=
  { function := loopFunction initial, body := entryBlock initial, base := 1
    regs := ((Array.replicate 17 none).set! 0 (some (.word n))).set! 1 (some (.ptr 0 0))
    joins := #[none, none] }

/-- Only the length, input pointer, accumulator pointer and index are read on entry to the
header. The body overwrites the scratch registers on every iteration. -/
private def atHeader (initial n i : Nat) (s : Scratch) : Frame :=
  { function := loopFunction initial, body := headerBlock, base := 1
    regs := #[some (.word n), some (.ptr 0 0), some (.word initial), some (.ptr 1 0),
      some .unit, some (.word 0), some (.word i), s 0, s 1, s 2, s 3, s 4, s 5, s 6, s 7, s 8, none]
    joins := #[some (#[], exitBlock), some (#[⟨⟨6⟩, false, .usize⟩], headerBlock)] }

private theorem read_element (w : SizeWidth) (xs : List UInt64) (a : UInt64) (i : Nat)
    (hi : i < xs.length) :
    (Eval.primitive w (.load word) [.ptr 0 (i * 8)]).run (liveMemory xs a) =
      .ok (.word xs[i].toNat, liveMemory xs a) := by
  have read := Eval.load_input w word (xs.toArray.map fun x => .word x.toNat) (liveMemory xs a)
    (id := 0) (i := i) (writable := false) rfl (by simpa using hi) (by cases w <;> decide)
  simpa [word, NativeType.width, Cde.Scalar.width, Cde.IntType.width] using read

private theorem iteration (w : SizeWidth) (p : Program) (xs : List UInt64)
    (fits : xs.length * 8 < 2 ^ w.bits) (initial : Nat) (i : Nat) (hi : i < xs.length)
    (a : UInt64) (s : Scratch) :
    ∃ s', ∀ fuel, Eval.run w p (fuel + 11) (atHeader initial xs.length i s) [] (liveMemory xs a) =
      Eval.run w p fuel (atHeader initial xs.length (i + 1) s') [] (liveMemory xs (a + xs[i] * xs[i])) := by
  let x := xs[i]
  let b := a + x * x
  let saved : Array (Option Value) := #[some (.word 1), some (.ptr 0 (i * 8)), some (.word x.toNat),
    some (.word a.toNat), some (.word (x * x).toNat), some (.word b.toNat), some .unit,
    some (.word 1), some (.word (i + 1))]
  refine ⟨fun j => saved[j.val]?.join, fun fuel => ?_⟩
  have offset : (i * 8) % 2 ^ w.bits = i * 8 := Nat.mod_eq_of_lt (by omega)
  have increment : (i + 1) % 2 ^ w.bits = i + 1 := Nat.mod_eq_of_lt (by omega)
  have guard : (if decide (i < xs.length) then 1 else 0 : Nat) = 1 := by simp [hi]
  have read := read_element w xs a i hi
  apply Eq.trans (Eval.run_primitive (v := .word 1) (mem' := liveMemory xs a) (i := 2)
    (by rfl') (by rfl') (by rfl') (by
      with_unfolding_all change Except.ok (Value.word (if decide (i < xs.length) then 1 else 0), _) = _
      rw [guard]) (by change 7 < 17; decide))
  apply Eq.trans (Eval.run_case (n := 1) (by rfl') rfl (by rfl'))
  apply Eq.trans (Eval.run_primitive (i := 3) (v := .ptr 0 (i * 8)) (mem' := liveMemory xs a)
    (by rfl') (by rfl') (by rfl') (by
      with_unfolding_all
        change Except.ok (Value.ptr 0 ((0 + i * 8) % 2 ^ w.bits), _) = _
        rw [Nat.zero_add, offset]) (by change 8 < 17; decide))
  apply Eq.trans (Eval.run_primitive (i := 4) (by rfl') (by rfl') (by rfl') read (by change 9 < 17; decide))
  apply Eq.trans (Eval.run_primitive (i := 5) (v := .word a.toNat) (mem' := liveMemory xs a)
    (by rfl') (by rfl') (by rfl') (by rfl') (by change 10 < 17; decide))
  apply Eq.trans (Eval.run_primitive (i := 6) (v := .word (x * x).toNat) (mem' := liveMemory xs a)
    (by rfl') (by rfl') (by rfl') (by rw [UInt64.toNat_mul]; rfl') (by change 11 < 17; decide))
  apply Eq.trans (Eval.run_primitive (i := 7) (v := .word b.toNat) (mem' := liveMemory xs a)
    (by rfl') (by rfl') (by rfl') (by dsimp only [b]; rw [UInt64.toNat_add]; rfl') (by change 12 < 17; decide))
  apply Eq.trans (Eval.run_primitive (i := 8) (v := .unit) (mem' := liveMemory xs b)
    (by rfl') (by rfl') (by rfl') (by rfl') (by change 13 < 17; decide))
  apply Eq.trans (Eval.run_literal (by rfl') (by cases w <;> rfl) (by change 14 < 17; decide))
  apply Eq.trans (Eval.run_primitive (i := 9) (v := .word (i + 1)) (mem' := liveMemory xs b)
    (by rfl') (by rfl') (by rfl') (by
      with_unfolding_all change Except.ok (Value.word ((i + 1) % 2 ^ w.bits), _) = _
      rw [increment]) (by change 15 < 17; decide))
  rfl'

private theorem exit_loop (w : SizeWidth) (p : Program) (xs : List UInt64)
    (initial : Nat) (a : UInt64) (s : Scratch) (spare : Nat) :
    Eval.run w p (spare + 5) (atHeader initial xs.length xs.length s) [] (liveMemory xs a) =
      .ok (.word a.toNat, #[input xs]) := by
  apply Eq.trans (Eval.run_primitive (v := .word 0) (mem' := liveMemory xs a) (i := 2)
    (by rfl') (by rfl') (by rfl') (by
      with_unfolding_all
        change Except.ok (Value.word (if decide (xs.length < xs.length) then 1 else 0), _) = _
        simp) (by change 7 < 17; decide))
  rfl'

private theorem enter_loop (w : SizeWidth) (xs : List UInt64) (initial : UInt64)
    (bound : xs.length < 2 ^ w.bits) (fuel : Nat) :
    let f := loopFunction initial.toNat
    Eval.execute #[f] `sum_squares_u64 #[.word xs.length, .ptr 0 0] (fuel + 7) #[input xs] w =
      Eval.run w #[f] fuel (atHeader initial.toNat xs.length 0 (fun _ => none)) [] (liveMemory xs initial) := by
  with_unfolding_all
    dsimp only
    let args := (#[.size, .ptr] : Array NativeType).zip (#[.word xs.length, .ptr 0 0] : Array Value)
    change (if args.all _ then _ else _) = _
    split
    · change Eval.run w #[loopFunction initial.toNat] (fuel + 7) (atEntry initial.toNat xs.length) [] #[input xs] = _
      apply Eq.trans (Eval.run_primitive (i := 0) (v := .ptr 1 0)
        (mem' := #[input xs, ⟨word, #[none], true⟩])
        (by rfl') (by rfl') (by rfl') (by cases w <;> rfl') (by change 3 < 17; decide))
      apply Eq.trans (Eval.run_literal (by rfl') (by exact decide_eq_true initial.toNat_lt_size)
        (by change 2 < 17; decide))
      cases w <;> rfl'
    · next invalid =>
      exfalso
      apply invalid
      rw [Array.all_eq_true]
      intro i hi
      change i < 2 at hi
      have slots : i = 0 ∨ i = 1 := by omega
      rcases slots with rfl | rfl
      · exact decide_eq_true bound
      · rfl

/-- The compiled loop implements the unsigned word fold for every initial accumulator.
The byte extent fits the target pointer width, so successive element addresses cannot wrap.
The return restores caller memory to the original, read-only input allocation. -/
theorem compiled_sum_of_squares_from_correct (initial : UInt64) (xs : List UInt64)
    (w : SizeWidth) (fits : xs.length * 8 < 2 ^ w.bits) (spare : Nat) :
    let memory := #[Eval.Allocation.uint64Input xs.toArray]
    (LLVMCde.compileArray .u64 .u64 "sum_squares_u64" (Kernel.sumOfSquaresFrom LLVMCde.backend initial)).map
      (fun f => Eval.execute #[f] `sum_squares_u64 #[.word xs.length, .ptr 0 0]
        (spare + 12 + xs.length * 11) memory w) =
      .ok (.ok (.word (xs.foldl (fun a x => a + x * x) initial).toNat, memory)) := by
  dsimp only
  rw [compile_loop]
  apply congrArg Except.ok
  rw [show spare + 12 + xs.length * 11 = spare + 5 + xs.length * 11 + 7 by omega]
  apply Eq.trans (enter_loop w xs initial (by omega) (spare + 5 + xs.length * 11))
  let header (i : Nat) (a : UInt64) (f : Frame) (m : Memory) :=
    ∃ s, f = atHeader initial.toNat xs.length i s ∧ m = liveMemory xs a
  apply Eval.run_counted_fold xs (fun a x => a + x * x) header (fun a => (.word a.toNat, #[input xs])) 11 5
  · intro i hi a f m inv
    obtain ⟨s, rfl, rfl⟩ := inv
    obtain ⟨s', step⟩ := iteration w _ xs fits initial.toNat i hi a s
    exact ⟨_, _, ⟨s', rfl, rfl⟩, step⟩
  · intro a f m inv
    obtain ⟨s, rfl, rfl⟩ := inv
    exact exit_loop w _ xs initial.toNat a s
  · exact ⟨_, rfl, rfl⟩

/-- The compiler and source interpreter agree on every returned word for the seeded family. -/
theorem compiled_sum_of_squares_from_agrees (initial : UInt64) (xs : List UInt64) (w : SizeWidth)
    (fits : xs.length * 8 < 2 ^ w.bits) (spare : Nat) (y : UInt64) :
    let memory := #[Eval.Allocation.uint64Input xs.toArray]
    ((LLVMCde.compileArray .u64 .u64 "sum_squares_u64" (Kernel.sumOfSquaresFrom LLVMCde.backend initial)).map
      (fun f => Eval.execute #[f] `sum_squares_u64 #[.word xs.length, .ptr 0 0]
        (spare + 12 + xs.length * 11) memory w) = .ok (.ok (.word y.toNat, memory))) ↔
      Semantics.execute (Kernel.sumOfSquaresFrom Semantics.backend initial
        (Semantics.array (t := .u64) xs.toArray)) = .ok y := by
  dsimp only
  rw [compiled_sum_of_squares_from_correct initial xs w fits spare, sumOfSquaresFrom_correct]
  simp [UInt64.toNat_inj]

/-- Running the same standalone kernel through both public entry points returns the same
word and preserves caller memory, for every seed and input whose byte extent fits the target. -/
theorem sum_of_squares_proc_agrees (initial : UInt64) (xs : List UInt64) (w : SizeWidth)
    (fits : xs.length * 8 < 2 ^ w.bits) (spare : Nat) (y : UInt64) :
    let p := Kernel.sumOfSquaresProc initial
    let memory := #[Eval.Allocation.uint64Input xs.toArray]
    ((LLVMCde.compileKernel "sum_squares_u64" p).map (fun ir =>
      Eval.execute ir `sum_squares_u64 #[.word xs.length, .ptr 0 0]
        (spare + 12 + xs.length * 11) memory w) = .ok (.ok (.word y.toNat, memory))) ↔
      (Semantics.runKernel "sum_squares_u64" p).map (fun f => f xs.toArray) = .ok (.ok y) := by
  dsimp only
  rw [compile_proc, source_proc]
  have target := compiled_sum_of_squares_from_correct initial xs w fits spare
  dsimp only at target
  rw [compile_loop] at target
  have ran := Except.ok.inj target
  dsimp only at ran
  change Except.ok (ε := String) (Eval.execute _ _ _ _ _ _) = _ ↔ _
  rw [ran]
  simp [UInt64.toNat_inj]

/-- Equality of the two evaluations after encoding the Lean word in the IR calling convention.
The sum type preserves the identity of a fault from either evaluator. -/
theorem sum_of_squares_proc_eval_eq (initial : UInt64) (xs : List UInt64) (w : SizeWidth)
    (fits : xs.length * 8 < 2 ^ w.bits) (spare : Nat) :
    let p := Kernel.sumOfSquaresProc initial
    let memory := #[Eval.Allocation.uint64Input xs.toArray]
    let irResult := (LLVMCde.compileKernel "sum_squares_u64" p).map (fun ir =>
      Eval.execute ir `sum_squares_u64 #[.word xs.length, .ptr 0 0] (spare + 12 + xs.length * 11) memory w)
    let sourceResult := (Semantics.runKernel "sum_squares_u64" p).map (fun f => f xs.toArray)
    irResult.map (fun result => result.mapError (Sum.inr : Eval.Fault → Semantics.Fault ⊕ Eval.Fault)) =
      sourceResult.map (fun result => (result.map (fun v => (Eval.Value.word v.toNat, memory))).mapError Sum.inl) := by
  have source := source_proc initial xs
  have ir := (sum_of_squares_proc_agrees initial xs w fits spare _).mpr source
  dsimp only at ir ⊢
  rw [ir, source]
  rfl

/-- The zero-initialized kernel used by the diagram agrees with its direct final interpretation. -/
theorem compiled_sum_of_squares64_agrees (xs : List UInt64) (w : SizeWidth)
    (fits : xs.length * 8 < 2 ^ w.bits) (spare : Nat) (y : UInt64) :
    let memory := #[Eval.Allocation.uint64Input xs.toArray]
    (LLVMCde.compileArray .u64 .u64 "sum_squares_u64" (Kernel.sumOfSquares LLVMCde.backend)).map
      (fun f => Eval.execute #[f] `sum_squares_u64 #[.word xs.length, .ptr 0 0]
        (spare + 12 + xs.length * 11) memory w) = .ok (.ok (.word y.toNat, memory)) ↔
      Semantics.execute (Kernel.sumOfSquares Semantics.backend
        (Semantics.array (t := .u64) xs.toArray)) = .ok y :=
  compiled_sum_of_squares_from_agrees 0 xs w fits spare y

end LeanGen.Examples.Strymonas.Benchmarks
