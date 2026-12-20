import LeanGen.Examples.Mandelbrot.Proofs.Trace
import LeanGen.Examples.Mandelbrot.Viewer.Frames

/-! Interpret the specification's canvas as indexed writes to a packed framebuffer. -/

set_option autoImplicit false

namespace LeanGen.Examples.Mandelbrot.Viewer
open Semantics
open Frames (write canvas)

/-- The viewer and the native test use four little-endian bytes per pixel. -/
def pack (xs : Array UInt32) : ByteArray :=
  ⟨Array.ofFn fun i : Fin (4 * xs.size) =>
    (xs[i.val / 4]'(by omega) >>> (8 * (i.val % 4)).toUInt32).toUInt8⟩

/-- A full frame of pixel words in the display's byte layout. -/
def Valid (buf : ByteArray) : Prop :=
  ∃ xs : Array UInt32, xs.size = width * height ∧ buf = pack xs

private theorem pack_zero (n : Nat) :
    ByteArray.mk (Array.replicate (4 * n) 0) = pack (Array.replicate n 0) := by
  apply congrArg ByteArray.mk
  apply Array.ext
  · simp
  · intro i hi hj
    simp

theorem valid_empty : Valid Frames.empty :=
  ⟨Array.replicate (width * height) 0, Array.size_replicate .., pack_zero _⟩

def image (ms : UInt64) := pack (Spec.frame (Spec.phaseAt ms))

theorem valid_image (ms : UInt64) : Valid (image ms) :=
  ⟨Spec.frame (Spec.phaseAt ms), by simp [Spec.frame], rfl⟩

private theorem prefix_bytes (s : ByteArray) (i : Nat) (x : UInt32) (j : Nat) (lt : j < 4 * i) :
    (write s i x)[j]! = s[j]! := by
  simp only [write]
  repeat rw [ByteArray.getElem!_set!_ne _ _ _ _ (by omega)]

private theorem pixel_bytes (s : ByteArray) (i : Nat) (x : UInt32) (j : Nat)
    (fits : 4 * (i + 1) ≤ s.size) (lo : 4 * i ≤ j) (hi : j < 4 * (i + 1)) :
    (write s i x)[j]! = (x >>> (8 * (j % 4)).toUInt32).toUInt8 := by
  simp only [write]
  rw [ByteArray.getElem!_set! _ _ _ _ (by simp only [ByteArray.size_set!]; omega),
    ByteArray.getElem!_set! _ _ _ _ (by simp only [ByteArray.size_set!]; omega),
    ByteArray.getElem!_set! _ _ _ _ (by simp only [ByteArray.size_set!]; omega)]
  split
  · rw [show j % 4 = 3 by omega]
  split
  · rw [show j % 4 = 2 by omega]
  split
  · rw [show j % 4 = 1 by omega]
  rw [show j % 4 = 0 by omega, show j = 4 * i by omega, ByteArray.getElem!_set!_self _ _ _ (by omega)]

private theorem paint_all (xs : Array UInt32) (s : ByteArray) (size : s.size = 4 * xs.size) :
    ((forM xs.zipIdx fun (x, i) => canvas.putPixel i x).run s).2 = pack xs := by
  let step : Nat → Stm ByteArray .unit := fun i buf => .ok ((), write buf i xs[i]!)
  have each := visit_pixels canvas xs step s (by
    intro i hi buf
    simp only [step, getElem!_pos xs i hi]
    rfl)
  have length : (pack xs).size = 4 * xs.size := by simp [ByteArray.size, pack]
  have go (n i : Nat) (count : i + n = xs.size) (buf : ByteArray)
      (cap : buf.size = 4 * xs.size)
      (written : ∀ j, j < 4 * i → buf[j]! = (pack xs)[j]!) :
      loop step i n buf = .ok ((), pack xs) := by
    induction n generalizing i buf with
    | zero =>
      have same : buf = pack xs := by
        apply ByteArray.ext_getElem (cap.trans length.symm)
        intro j hj hk
        rw [← getElem!_pos buf j hj, ← getElem!_pos (pack xs) j hk]
        exact written j (by omega)
      rw [same]
      rfl
    | succ n ih =>
      have hi : i < xs.size := by omega
      rw [loop]
      change loop step (i + 1) n (write buf i xs[i]!) = _
      rw [getElem!_pos xs i hi]
      refine ih (i + 1) (by omega) _ (by simp [write, cap]) ?_
      intro j hj
      by_cases lt : j < 4 * i
      · rw [prefix_bytes _ _ _ _ lt, written j lt]
      rw [pixel_bytes _ _ _ _ (by omega) (by omega) hj, getElem!_pos (pack xs) j (by omega)]
      have h : j < (pack xs).size := by omega
      change _ = (pack xs).data[j]'h
      simp only [pack, Array.getElem_ofFn]
      have eq : j / 4 = i := by omega
      subst i
      rfl
  rw [go xs.size 0 (by omega) s size (by simp)] at each
  exact (Prod.mk.inj (Except.ok.inj each)).2.symm

/-- The window observes exactly the specified little-endian bytes after painting. -/
theorem paint_correct (ms : UInt64) {buf : ByteArray} (valid : Valid buf) :
    Spec.paint (m := IO) canvas ms buf = pure (image ms) := by
  have size : buf.size = 4 * (Spec.frame (Spec.phaseAt ms)).size := by
    obtain ⟨xs, length, rfl⟩ := valid
    simp [pack, ByteArray.size, length, Spec.frame]
  rw [Spec.paint, Spec.drawFrame_run]
  exact congrArg (pure (f := IO)) (paint_all (Spec.frame (Spec.phaseAt ms)) buf size)

end LeanGen.Examples.Mandelbrot.Viewer
