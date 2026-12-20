import LeanGen.Examples.SDR.StreamItFm.Spec
import LeanGen.Examples.SDR.StreamItFm.Kernel
import LeanGen.Examples.ArrayCorrectness

set_option autoImplicit false

namespace LeanGen.Examples.SDR.StreamItFm

open Semantics Output

variable {cap : Nat}

theorem monauralize_correct (samples : List (Float32 × Float32))
    (fits : (Spec.monauralize samples).length ≤ cap) :
    Writes (Kernel.monauralize backend (array (t := .f32) (samples.map Prod.fst).toArray)
      (array (t := .f32) (samples.map Prod.snd).toArray) (buffer .f32 cap))
      (Spec.monauralize samples) := by
  apply writeArray_correct _ fits
  · intro s
    simp only [Spec.monauralize, List.length_map, indexMin_apply, bind_ok, pure_eq_ok,
      Cde.Dim.eval, List.size_toArray, Nat.min_self]
  · intro i hi s
    unfold Spec.monauralize at hi ⊢
    rw [List.getElem_map]
    rw [List.length_map] at hi
    simp only [mul_apply, lit_apply, add_apply, getAtIndex_array, bind_ok, pure_eq_ok,
      List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem hi]
    rfl

theorem fmDemodulator_correct (gain : Float32) (samples : List Float32)
    (fits : (Spec.fmDemodulator gain samples).length ≤ cap) :
    Writes (Kernel.fmDemodulator backend gain (array (t := .f32) samples.toArray)
      (buffer .f32 cap)) (Spec.fmDemodulator gain samples) := by
  apply writeArray_correct _ fits
  · intro s
    simp only [Spec.fmDemodulator, List.length_zipWith, List.length_drop, indexMin_apply, index_apply,
      bind_ok, pure_eq_ok, Cde.Dim.eval, List.size_toArray,
      ite_eq_left (Nat.min_le_right ..)]
    rw [Nat.min_eq_right (Nat.sub_le ..)]
    cases samples <;> simp
  · intro i hi s
    unfold Spec.fmDemodulator at hi ⊢
    rw [List.getElem_zipWith, List.getElem_drop]
    simp only [List.length_zipWith, List.length_drop] at hi
    have prev : i < samples.length := by omega
    have curr : i+1 < samples.length := by omega
    simp only [mul_apply, lit_apply, Cde.atan, Cde.tbaseZero,
      Cde.MathOp.eval, Cde.MathOp.eval32, getAtIndex_array,
      indexNext_apply, Cde.Dim.eval, bind_ok, pure_eq_ok, List.size_toArray,
      Nat.min_eq_left (Nat.le_of_lt curr), List.getElem?_toArray,
      List.getElem?_eq_getElem prev, List.getElem?_eq_getElem curr,
      readElement, Option.elim_some, Nat.add_comm 1 i]

private def accumulate : Option Float32 → List Float32 → Float32
  | none, [] => 0
  | none, x :: xs => xs.foldl (· + ·) x
  | some a, xs => xs.foldl (· + ·) a

private theorem products_fold (xs : Array Float32) :
    xs.foldl (· + ·) (xs[0]?.getD 0) (start := 1) = accumulate none xs.toList := by
  rw [Array.foldl_eq_foldl_extract, ← Array.foldl_toList, Array.toList_extract,
    List.extract_eq_take_drop, List.take_of_length_le (by simp), ← Array.getElem?_toList]
  cases xs.toList <;> rfl

private theorem taps_ok (xs : Array Float32) (s : (region .f32 cap).denote) (i stride : Nat)
    (ws : List Float32) (inside : i * stride + ws.length ≤ xs.size)
    (acc : Option (backend.Exp (region .f32 cap) .f32)) (init : Option Float32)
    (ha : match acc, init with
      | none, none => True
      | some a, some v => a s = .ok v
      | _, _ => False) :
    Kernel.taps backend (array (t := .f32) xs) (fun _ => .ok i) (backend.dim (.fixed stride))
      (ws.map backend.lit) acc s = .ok (accumulate init
        (ws.zipWith (· * ·) (((xs.toList.drop (i*stride)).take ws.length).reverse))) := by
  induction ws generalizing acc init with
  | nil =>
    cases acc <;> cases init <;> simp [Kernel.taps, accumulate] at ha ⊢
    all_goals first | contradiction | exact ha
  | cons w ws ih =>
    rw [List.length_cons] at inside
    have lt : i * stride + ws.length < xs.size := by omega
    let j := backend.indexMulAdd (σ := region .f32 cap) (fun _ => .ok i)
      (backend.dim (.fixed stride)) (backend.dim (.fixed ws.length)) (backend.dim (.fixed xs.size))
    have get : backend.getAtIndex (array (t := .f32) xs) j s = .ok xs[i*stride+ws.length] := by
      simp only [j, getAtIndex_array, indexMulAdd_apply, bind_ok, Cde.Dim.eval, pure_eq_ok,
        ite_eq_left (Nat.le_of_lt lt), Array.getElem?_eq_getElem lt]
      rfl
    have term : backend.mul (backend.lit w) (backend.getAtIndex (array (t := .f32) xs) j) s =
        .ok (w * xs[i*stride+ws.length]) := by rw [mul_apply, get]; rfl
    have hw : ws.length < (xs.toList.drop (i*stride)).length := by simp; omega
    rw [List.map_cons, Kernel.taps.eq_def]
    simp only [List.length_map]
    rw [List.length_cons, List.take_succ_eq_append_getElem hw, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.zipWith_cons_cons, List.getElem_drop, Array.getElem_toList]
    cases acc <;> cases init
    · exact ih (by omega) _ (some (w * xs[i*stride+ws.length])) term
    · contradiction
    · contradiction
    · rename_i a v
      apply ih (by omega) _ (some (v + w * xs[i*stride+ws.length]))
      change a s = .ok v at ha
      change backend.add a (backend.mul (backend.lit w) (backend.getAtIndex (array (t := .f32) xs) j))
        s = _
      rw [add_apply, ha, term]
      rfl

theorem firFilter_correct (weights samples : Array Float32) (decimation : Nat)
    (fits : (Spec.firFilter weights samples decimation).size ≤ cap) :
    Writes (Kernel.firFilter backend weights decimation (array (t := .f32) samples) (buffer .f32 cap))
      (Spec.firFilter weights samples decimation).toList := by
  have coefficients :
      List.ofFn (backend.staticAt (σ := region .f32 cap) (k := .f32) ⟨weights.toVector⟩) =
        weights.toList.map (backend.lit (k := .f32)) := by
    apply List.ext_getElem <;> simp [Cde.staticAt]
  unfold Kernel.firFilter Cde.newStaticArray
  simp only [coefficients]
  apply writeArray_correct _ (by simpa using fits)
  · intro s
    rw [Array.length_toList]
    by_cases empty : weights.isEmpty
    · simp [empty, Spec.firFilter]
    have pos : 0 < weights.size := by simpa [Array.isEmpty, Nat.pos_iff_ne_zero] using empty
    by_cases short : samples.size < weights.size
    · simp [Spec.firFilter, empty, Cde.Dim.eval, short]
    have le := Nat.le_of_not_gt short
    have bound : (samples.size - weights.size) / (decimation+1) + 1 ≤ samples.size := by
      have := Nat.div_le_self (samples.size - weights.size) (decimation+1)
      omega
    simp [Spec.firFilter, empty, Cde.Dim.eval, short, le, Nat.min_eq_left bound]
  · intro i hi s
    by_cases empty : weights.isEmpty
    · simp [Spec.firFilter, empty] at hi
    by_cases short : samples.size < weights.size
    · simp [Spec.firFilter, short] at hi
    simp [Spec.firFilter, empty, short] at hi
    have hi' : i * (decimation+1) ≤ samples.size - weights.size :=
      (Nat.le_div_iff_mul_le (Nat.succ_pos decimation)).mp (Nat.le_of_lt_succ hi)
    have inside : i * (decimation+1) + weights.toList.length ≤ samples.size := by simp; omega
    rw [taps_ok samples s i (decimation+1) weights.toList inside none none trivial]
    rw [Array.getElem_toList]
    simp only [Spec.firFilter, Bool.eq_false_iff.mpr empty, decide_eq_false short, Bool.or_self,
      Bool.false_eq_true, ite_false, Id.run, pure, Array.getElem_ofFn, products_fold]
    simp

end LeanGen.Examples.SDR.StreamItFm
