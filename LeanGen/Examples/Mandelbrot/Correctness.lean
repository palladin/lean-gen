import LeanGen.Examples.Mandelbrot.Proofs.Frame
import LeanGen.Examples.Mandelbrot.Proofs.Trace

/-! # Mandelbrot correctness

`escape_correct` and `frame_correct` relate the reference Cde kernel to `Spec`.
`Optimized.evaluation_eq` proves that grouping four pixels preserves its behavior.
`drawFrame_correct` gives the resulting image for every timestamp.
`drawFrame_state_correct` applies to every stateful clock and canvas.
`drawFrame_trace_correct` matches every clock read and pixel write in order.
`drawFrame_eq_capture` relates the optimized kernel to the recording canvas.
`demo_correct` covers the entire application with its modeled effects.

For the native executable, `Viewer.demo_correct` in `Proofs/Viewer.lean`
assumes the linked renderer implements the Cde buffer writes. The separate
`Viewer.Prefix.reusable` theorem requires the IO handlers to respect buffer ownership.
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

/-- The two kernels agree for every initial buffer, including the first failed
write when there is too little space for the frame. -/
theorem evaluation_eq : Reference.run source = Reference.run Reference.source := by
  funext phase xs
  unfold Reference.run
  rw [frame_state_eq]

/-- The shared behavior is the existing Cde kernel, including its suffix
preservation guarantee for a buffer larger than the frame. -/
theorem reference_result (phase : Float) (xs : Array UInt32) (fits : width * height ≤ xs.size) :
    Reference.run Reference.source phase xs =
      .ok ((width * height).toUInt64,
        ((Spec.frame phase).toList ++ xs.toList.drop (width * height)).toArray) := by
  obtain ⟨dst,run,writes⟩ := frame_correct phase fits xs.toVector
  unfold Reference.run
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
theorem optimized_frame_correct (phase : Float) (xs : Array UInt32)
    (fits : width * height ≤ xs.size) :
    Reference.run Optimized.source phase xs =
      .ok ((width * height).toUInt64,
        ((Spec.frame phase).toList ++ xs.toList.drop (width * height)).toArray) := by
  rw [Optimized.evaluation_eq, Optimized.reference_result phase xs fits]

private theorem record_pixels (xs : Array (UInt32 × Nat)) (s : Spec.Trace) :
    ((forM xs fun (rgb, i) => Spec.recordPixel i rgb).run s).2 =
      { s with pixels := s.pixels ++ xs.map Prod.swap } := by
  obtain ⟨xs⟩ := xs
  change ((forM xs.toArray fun (rgb, i) => Spec.recordPixel i rgb).run s).2 =
    { s with pixels := s.pixels ++ xs.toArray.map Prod.swap }
  rw [List.forM_toArray, List.map_toArray]
  induction xs generalizing s with
  | nil => simp; rfl
  | cons p xs ih =>
    rw [List.forM_eq_forM, List.forM_cons]
    rw [List.map_cons, List.toArray_cons, ← Array.append_assoc, Array.append_singleton]
    exact ih { s with pixels := s.pixels.push p.swap }

/-- Drawing samples the clock once and writes each pixel exactly once in order. -/
theorem capture_correct (ms : UInt64) :
    Spec.capture Spec.drawFrame ms =
      ⟨#[(0, ms)], (Spec.frame (Spec.phaseAt ms)).zipIdx.map Prod.swap⟩ := by
  rw [Spec.capture, Spec.drawFrame_run]
  have h := record_pixels (Spec.frame (Spec.phaseAt ms)).zipIdx { samples := #[(0, ms)] }
  rw [Array.empty_append] at h
  exact h

/-- Exactly one sample before the first write, followed by every indexed color
in row-major order. No native renderer or window assumptions are needed. -/
theorem drawFrame_effects (ms : UInt64) :
    Optimized.capture ms = .ok ((width * height).toUInt64,
      ⟨#[(0, ms)], (Spec.frame (Spec.phaseAt ms)).zipIdx.map Prod.swap⟩) := by
  rw [drawFrame_trace_correct, capture_correct]

private theorem sample_clock (env : Cde.Dim.Env) (ms : UInt64)
    (out : (kernelOperations env).Local Reference.σ Reference.element)
    (paint : (kernelOperations env).Exp Reference.σ .f64 →
      (kernelOperations env).Stm Reference.σ .u64) :
    (Kernel.handlers (kernelOperations env) (fun _ => .ok ms) out).clock.elapsedMs
      (fun t => (kernelOperations env).letL (Kernel.phaseAt (kernelOperations env) t) paint) =
    paint (fun _ => .ok (Spec.phaseAt ms)) := by rfl

/-- The viewer's Cde kernel produces the specified frame at every clock reading.
The capacity beyond the last pixel is unchanged. -/
theorem drawFrame_correct (ms : UInt64) (xs : Array UInt32)
    (fits : width * height ≤ xs.size) :
    Optimized.runKernel ms xs = .ok ((width * height).toUInt64,
      ((Spec.frame (Spec.phaseAt ms)).toList ++ xs.toList.drop (width * height)).toArray) := by
  rw [← optimized_frame_correct _ _ fits]
  unfold Optimized.runKernel Optimized.drawFrame
  dsimp only
  rw [sample_clock]
  rfl

/-- An exact-size output contains just the specified frame. -/
theorem drawFrame_exact (ms : UInt64) (xs : Array UInt32) (size : xs.size = width * height) :
    Optimized.runKernel ms xs = .ok ((width * height).toUInt64, Spec.frame (Spec.phaseAt ms)) := by
  rw [drawFrame_correct ms xs (Nat.le_of_eq size.symm),
    List.drop_eq_nil_of_le (by simp [size]), List.append_nil, Array.toArray_toList]

/-- With an exact-size buffer, the two interpretations observe the same pixels. -/
theorem drawFrame_eq_capture (ms : UInt64) (xs : Array UInt32)
    (size : xs.size = width * height) :
    Optimized.runKernel ms xs =
      .ok ((width * height).toUInt64, (Spec.capture Spec.drawFrame ms).pixels.map Prod.snd) := by
  rw [drawFrame_exact ms xs size, capture_correct]
  dsimp only
  rw [Array.map_map, show (Prod.snd ∘ Prod.swap : UInt32 × Nat → UInt32) = Prod.fst from rfl,
    Array.zipIdx_map_fst]

/-- Replacing the frame computation preserves the entire effectful demo.
There is no bound on its duration or restriction on the sequence of clock replies. -/
theorem demo_correct {m : Type → Type} [Monad m] [MonadFinally m] {Frame : Type}
    (window : Window m Frame) (nowMs : m Nat) (canvas : Canvas Nat UInt32 (StateM Frame Unit))
    (blank : Frame) (onFault : Fault → m Frame) :
    Optimized.demo window nowMs canvas blank onFault = Spec.demo window nowMs canvas blank := by
  unfold Optimized.demo Spec.demo
  congr 1
  funext ms pixels
  rw [drawFrame_state_correct]
  rfl

end LeanGen.Examples.Mandelbrot
