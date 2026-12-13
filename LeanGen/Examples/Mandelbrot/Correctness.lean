import LeanGen.Examples.Mandelbrot.Proofs.Frame
import LeanGen.Examples.Mandelbrot.Proofs.Grouping

/-! # Mandelbrot correctness

`escape_correct` and `frame_correct` relate the reference Cde kernel to `Spec`.
`Optimized.evaluation_eq` proves that grouping four pixels preserves its behavior.
`optimized_frame_correct` gives the resulting image for the viewer's kernel.

The machine proofs use separate Kraken environments. See `Viewer.native_eq_reference`
in `Proofs/AArch64Machine.lean` and `X86.native_eq_reference` in
`LeanGenX64/MandelbrotMachine.lean`.
-/

set_option autoImplicit false

namespace LeanGen.Examples.Mandelbrot

open Semantics Output

/-- All input bit patterns, including nonfinite coordinates and a zero budget. -/
theorem escape_correct (cx cy : Float32) (limit : UInt32) :
    evalKernel Kernel.escapeProc (cx, cy, limit) = .ok (Spec.escape cx cy limit) := by
  change Prod.fst <$> Kernel.escape backend (fun _ => .ok cx) (fun _ => .ok cy)
    (fun _ => .ok limit) () = _
  rw [escape_eval]
  rfl

/-- For every phase, the kernel writes the entire specified frame in row-major
order, returns the pixel count and leaves extra capacity untouched. -/
theorem frame_correct {cap : Nat} (phase : Float) (fits : width * height ≤ cap) :
    Writes (Kernel.frame backend (fun _ => .ok phase) (buffer .u32 cap))
      (Spec.frame phase).toList :=
  render_correct phase (width * height) fits

namespace Optimized

open Reference (reference)

variable {g : Native.Generator}

/-- The two kernels agree for every initial buffer, including the first failed
write when there is too little space for the frame. -/
theorem evaluation_eq : Reference.eval (model g) = Reference.eval (reference g) := by
  funext phase xs
  unfold Reference.eval
  rw [frame_state_eq]

/-- The shared behavior is the existing Cde kernel, including its suffix
preservation guarantee for a buffer larger than the frame. -/
theorem reference_result (phase : Float) (xs : Array UInt32) (fits : width * height ≤ xs.size) :
    Reference.eval (reference g) phase xs =
      .ok ((width * height).toUInt64,
        ((Spec.frame phase).toList ++ xs.toList.drop (width * height)).toArray) := by
  obtain ⟨dst,run,writes⟩ := frame_correct phase fits xs.toVector
  unfold Reference.eval
  rw [ref_eval, run]
  have len : (Spec.frame phase).toList.length = width * height := by simp [Spec.frame]
  rw [len] at writes
  have eq := congrArg List.toArray writes
  simp [Vector.toList] at eq
  rw [len, ← eq]
  rfl

end Optimized

/-- The optimized renderer returns the pixel count and the specified image.
It leaves any pixels beyond the frame unchanged. -/
theorem optimized_frame_correct (g : Native.Generator) (phase : Float) (xs : Array UInt32)
    (fits : width * height ≤ xs.size) :
    Reference.eval (Optimized.model g) phase xs =
      .ok ((width * height).toUInt64,
        ((Spec.frame phase).toList ++ xs.toList.drop (width * height)).toArray) := by
  rw [Optimized.evaluation_eq, Optimized.reference_result phase xs fits]

end LeanGen.Examples.Mandelbrot
