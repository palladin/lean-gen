import LeanGen.Examples.Mandelbrot.Proofs.Grouping

/-! The optimized loop, interpreted through the same clock and canvas as the
specification, is an ordered traversal of the specified image. -/

set_option autoImplicit false

namespace LeanGen.Examples.Mandelbrot
open Semantics

variable {S : Type}

private def update (canvas : Canvas Nat UInt32 (StateM S Unit)) (s : S) (p : UInt32 × Nat) :=
  ((canvas.putPixel p.2 p.1).run s).2

private theorem traverse (canvas : Canvas Nat UInt32 (StateM S Unit))
    (xs : Array (UInt32 × Nat)) (s : S) :
    xs.toList.foldl (update canvas) s =
      ((forM xs fun (rgb, i) => canvas.putPixel i rgb).run s).2 := by
  obtain ⟨xs⟩ := xs
  change xs.foldl _ s = ((forM xs.toArray fun (rgb, i) => canvas.putPixel i rgb).run s).2
  rw [List.forM_toArray]
  induction xs generalizing s with
  | nil => rfl
  | cons p xs ih =>
    rw [List.foldl_cons, List.forM_eq_forM, List.forM_cons]
    exact ih _

/-- A semantic counted loop is a traversal if every iteration implements
the matching indexed canvas write. -/
theorem visit_pixels (canvas : Canvas Nat UInt32 (StateM S Unit)) (xs : Array UInt32)
    (step : Nat → Stm S .unit) (s : S)
    (one : ∀ i (hi : i < xs.size) t, step i t = .ok ((canvas.putPixel i xs[i]).run t)) :
    loop step 0 xs.size s =
      .ok ((), ((forM xs.zipIdx fun (rgb, i) => canvas.putPixel i rgb).run s).2) := by
  let input := xs.zipIdx.toList
  have body (i : Nat) (p : UInt32 × Nat) (t : S) (h : input[i]? = some p) :
      step i t = .ok ((), update canvas t p) := by
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
    have lt : i < xs.size := by simpa [input] using hi
    rw [one i lt]
    simp only [input, Array.getElem_toList, Array.getElem_zipIdx, Nat.zero_add, update]
    cases (canvas.putPixel i xs[i]).run t with
    | mk u _ => cases u; rfl
  have result := loop_eq_foldl input step (update canvas) body input 0 s rfl
  rw [show input.length = xs.size by simp [input]] at result
  rw [← traverse]
  exact result

private theorem visit_frame (ctx : Spec.Ctx (StateM S)) (initial : S) (phase : Float) (s : S) :
    loop (Optimized.put (mem := S) (σ := .empty) (Optimized.adapt ctx initial).canvas phase)
      0 (width * height) s =
      .ok ((), ((forM (Spec.frame phase).zipIdx fun (rgb, i) =>
        ctx.canvas.putPixel i rgb).run s).2) := by
  let step := Optimized.put (mem := S) (σ := .empty) (Optimized.adapt ctx initial).canvas phase
  have all := visit_pixels ctx.canvas (Spec.frame phase) step s (by
    intro i hi t
    simp only [Spec.frame, Array.getElem_ofFn]
    rfl)
  rw [show (Spec.frame phase).size = width * height by simp [Spec.frame]] at all
  exact all

private theorem sample (ctx : Spec.Ctx (StateM S)) (s : S)
    (paint : (Optimized.interpreter s).Exp .empty .f64 →
      (Optimized.interpreter s).Stm .empty .u64) :
    (Optimized.adapt ctx s).clock.elapsedMs
      (fun t => (Optimized.interpreter s).letL (Kernel.phaseAt (Optimized.interpreter s) t) paint) s =
    paint (fun _ => .ok (Spec.phaseAt (ctx.clock.elapsedMs.run s).1)) (ctx.clock.elapsedMs.run s).2 :=
  rfl

/-- Separate the clock transition from the ordered canvas writes. -/
theorem Spec.drawFrame_run (ctx : Spec.Ctx (StateM S)) (s : S) :
    ((Spec.drawFrame ctx).run s).2 =
      ((forM (Spec.frame (Spec.phaseAt (ctx.clock.elapsedMs.run s).1)).zipIdx fun (rgb, i) =>
        ctx.canvas.putPixel i rgb).run (ctx.clock.elapsedMs.run s).2).2 := by
  rw [Spec.drawFrame, StateT.run_bind]
  rfl

/-- Any stateful clock and canvas observe exactly the same state changes in
the optimized Cde kernel and the high-level drawing specification. -/
theorem drawFrame_state_correct (ctx : Spec.Ctx (StateM S)) (s : S) :
    Optimized.runWith ctx s =
      .ok ((width * height).toUInt64, ((Spec.drawFrame ctx).run s).2) := by
  unfold Optimized.runWith Optimized.drawFrame
  dsimp only
  rw [sample, Optimized.paint_eq, visit_frame, bind_ok, Spec.drawFrame_run]
  rfl

/-- Clock samples and all indexed writes agree, including their interleaving. -/
theorem drawFrame_trace_correct (ms : UInt64) :
    Optimized.capture ms = .ok ((width * height).toUInt64, Spec.capture Spec.drawFrame ms) := by
  rw [Optimized.capture, drawFrame_state_correct, Spec.capture]

end LeanGen.Examples.Mandelbrot
