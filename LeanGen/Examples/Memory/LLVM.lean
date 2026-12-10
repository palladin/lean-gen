import LeanGen.Examples.Memory.Correctness
import LeanGen.LLVM.MutArrayPreservation

set_option autoImplicit false
namespace LeanGen.Examples.Memory
open LLVM LLVM.Preservation

private theorem square_compiles (w : SizeWidth) : ∃ f,
    LLVMCde.compileMutArray "square_in_place" Kernel.squareInPlace = .ok f ∧ f.widthsFit w = true := by
  let compiled := LLVMCde.compileMutArray "square_in_place" Kernel.squareInPlace
  have checked : (compiled.toOption.any (·.widthsFit w)) = true := by cases w <;> rfl'
  cases h : compiled with
  | error msg => simp [h, Except.toOption, Option.any] at checked
  | ok f => exact ⟨f, h, by simpa [h, Except.toOption, Option.any] using checked⟩

/-- For either target width the compiled kernel returns the exact count and replaces the
caller's array with the squared words. All earlier caller allocations survive the return. -/
theorem compiled_square_in_place (xs : Array UInt32) (w : SizeWidth) (prior : Eval.Memory)
    (fits : (NativeType.scalar .u32).allocationFits w xs.size = true) :
    ∃ fuel, (LLVMCde.compileMutArray "square_in_place" Kernel.squareInPlace).map (fun f =>
      Eval.execute (Program.lower #[f] w) `square_in_place #[.word xs.size, .ptr prior.size 0]
        fuel (prior.push (mutArrayInput .u32 xs)) w) =
      .ok (.ok (.word (Spec.squareInPlace xs).1, prior.push (mutArrayInput .u32 (Spec.squareInPlace xs).2))) := by
  obtain ⟨f, compiled, widths⟩ := square_compiles w
  have agrees := mut_array_correct_of_widths Kernel.squareInPlace "square_in_place" w xs prior compiled widths fits
  rw [squareInPlace_correct] at agrees
  obtain ⟨fuel, raw, block, run, decoded, buffer⟩ := agrees
  have countFits : xs.size < 2 ^ 64 := Nat.lt_of_lt_of_le (fits_length fits)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by cases w <;> decide))
  have word := word_of_decode_int decoded
  rw [Cde.Scalar.toBits_u64] at word
  have count : (Spec.squareInPlace xs).1.toUInt64.toNat = (Spec.squareInPlace xs).1 := by
    simp [Spec.squareInPlace, Nat.mod_eq_of_lt countFits]
  rw [count] at word
  refine ⟨fuel, ?_⟩
  rw [compiled]
  exact congrArg Except.ok (run.trans (by rw [word, buffer.eq_int_input]))

end LeanGen.Examples.Memory
