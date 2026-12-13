import LeanGen.Examples.SDR.AmRadio.Spec
import LeanGen.Examples.SDR.AmRadio.Kernel
import LeanGen.Examples.ArrayCorrectness

set_option autoImplicit false

namespace LeanGen.Examples.SDR.AmRadio

open Semantics Output

variable {cap : Nat}

variable {α : Type} {r : Nat}

private theorem upsample_length (r : Nat) (xs : List α) :
    (Spec.upsample r xs).length = xs.length * r := by
  induction xs with
  | nil => simp [Spec.upsample]
  | cons x xs ih =>
    rw [show Spec.upsample r (x :: xs) = List.replicate r x ++ Spec.upsample r xs from rfl]
    simp [ih, Nat.add_mul, Nat.add_comm]

private theorem repeated (hr : 0 < r) (xs : List α) (i : Nat) :
    (Spec.upsample r xs)[i]? = xs[i / r]? := by
  induction xs generalizing i with
  | nil => simp [Spec.upsample]
  | cons x xs ih =>
    rw [show Spec.upsample r (x :: xs) = List.replicate r x ++ Spec.upsample r xs from rfl]
    by_cases h : i < r
    · rw [List.getElem?_append_left (by simpa using h), List.getElem?_replicate_of_lt h,
        Nat.div_eq_of_lt h]
      rfl
    · have h' : (i - r) / r + 1 = i / r := by
        rw [← Nat.add_div_right _ hr, Nat.sub_add_cancel (by omega)]
      rw [List.getElem?_append_right (by simp; omega), List.length_replicate, ih, ← h']
      rfl

private theorem offset_lt (hr : 0 < r) {i n : Nat} (hi : i < n / r) :
    i * r + (r-1) < n := by
  have := (Nat.le_div_iff_mul_le hr).mp (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at this
  omega

private theorem last_sample (hr : 0 < r) (xs : List α) :
    (Spec.decimate r xs).length = xs.length / r ∧
    ∀ i, i < xs.length / r → (Spec.decimate r xs)[i]? = xs[i*r + (r-1)]? := by
  rw [← List.reverse_reverse xs]
  generalize xs.reverse = ys
  induction ys with
  | nil => simp [Spec.decimate]
  | cons y ys ih =>
    rw [List.reverse_cons]
    generalize ys.reverse = xs at *
    have step : Spec.decimate r (xs ++ [y]) =
        Spec.decimate r xs ++ (if (xs.length+1) % r == 0 then [y] else []) := by
      simp only [Spec.decimate, List.zipIdx_append, List.filterMap_append, List.zipIdx_cons,
        List.zipIdx_nil, List.filterMap_cons, List.filterMap_nil, Nat.add_comm 1]
      by_cases last : (xs.length+1) % r = 0 <;> simp [last]
    rw [List.length_append, List.length_singleton, step]
    obtain ⟨len, h⟩ := ih
    constructor
    · rw [List.length_append, len]
      by_cases last : (xs.length+1) % r = 0
      · rw [Nat.succ_div_of_mod_eq_zero last, ite_eq_left (beq_iff_eq.mpr last)]
        rfl
      · rw [Nat.succ_div_of_mod_ne_zero last, ite_eq_right (mt beq_iff_eq.mp last)]
        rfl
    · intro i hi
      by_cases before : i < xs.length / r
      · rw [List.getElem?_append_left (by rwa [len]), h _ before,
          List.getElem?_append_left (offset_lt hr before)]
      · have last : (xs.length+1) % r = 0 := by
          apply Decidable.byContradiction
          intro hn
          rw [Nat.succ_div_of_mod_ne_zero hn] at hi
          exact before hi
        rw [Nat.succ_div_of_mod_eq_zero last] at hi
        change i < xs.length / r + 1 at hi
        have eq : i = xs.length / r := by omega
        have offset : i*r + (r-1) = xs.length := by
          have hd := Nat.div_add_mod' (xs.length+1) r
          rw [Nat.succ_div_of_mod_eq_zero last, ← eq, last, Nat.add_mul, Nat.one_mul] at hd
          omega
        rw [List.getElem?_append_right (by rw [len]; omega), len,
          ite_eq_left (beq_iff_eq.mpr last), offset, List.getElem?_append_right (by exact Nat.le_refl _)]
        simp [eq]

theorem upsample_correct (factor : USize) (hr : 0 < factor.toNat) (xs : List Float32)
    (fits : (Spec.upsample factor.toNat xs).length ≤ cap) :
    Writes (Kernel.upsample backend factor (array (t := .f32) xs.toArray) (buffer .f32 cap))
      (Spec.upsample factor.toNat xs) := by
  apply writeArray_correct _ fits
  · intro s
    rw [upsample_length] at fits ⊢
    change (if xs.length * factor.toNat ≤ cap then Except.ok _ else .error Fault.outOfBounds) = _
    rw [ite_eq_left fits]
    rfl
  · intro i hi s
    have lookup := repeated hr xs i
    rw [List.getElem?_eq_getElem hi] at lookup
    simp only [getAtIndex_array, indexDiv_apply, index_apply, bind_ok, pure_eq_ok,
      List.getElem?_toArray, ← lookup]
    rfl

theorem amModulate_correct (factor : USize) (hr : 0 < factor.toNat) (mu : Float32)
    (message carrier : List Float32)
    (fits : (Spec.amModulate factor.toNat mu message carrier).length ≤ cap) :
    Writes (Kernel.amModulate backend factor mu (array (t := .f32) message.toArray)
      (array (t := .f32) carrier.toArray) (buffer .f32 cap))
      (Spec.amModulate factor.toNat mu message carrier) := by
  apply writeArray_correct _ fits
  · intro s
    rw [Spec.amModulate, List.length_zipWith, upsample_length]
    rfl
  · intro i hi s
    unfold Spec.amModulate at hi ⊢
    have hm : i < (Spec.upsample factor.toNat message).length := by
      rw [List.length_zipWith] at hi; omega
    have hc : i < carrier.length := by rw [List.length_zipWith] at hi; omega
    rw [List.getElem_zipWith]
    simp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, mul_apply, add_apply, lit_apply,
      getAtIndex_array, indexDiv_apply, index_apply, bind_ok, pure_eq_ok, List.getElem?_toArray,
      ← repeated hr message i,
      List.getElem?_eq_getElem hm, List.getElem?_eq_getElem hc]
    rfl

private theorem selectLast_correct (factor : USize) (hr : 0 < factor.toNat) (xs : List Float32)
    (f : Float32 → Float32)
    (op : backend.Exp (region .f32 cap) .f32 → backend.Exp (region .f32 cap) .f32)
    (correct : ∀ x s v, x s = .ok v → op x s = .ok (f v))
    (fits : (Spec.decimate factor.toNat (xs.map f)).length ≤ cap) :
    Writes (Kernel.selectLast backend factor (array (t := .f32) xs.toArray) (buffer .f32 cap) op)
      (Spec.decimate factor.toNat (xs.map f)) := by
  obtain ⟨len, get⟩ := last_sample hr (xs.map f)
  rw [List.length_map] at len get
  apply writeArray_correct _ fits
  · intro s
    rw [len]
    rfl
  · intro i hi s
    have lt := hi
    rw [len] at lt
    have ok := offset_lt hr lt
    have hx := get i lt
    rw [List.getElem?_eq_getElem hi, List.getElem?_map, List.getElem?_eq_getElem ok] at hx
    rw [Option.map_some, Option.some.injEq] at hx
    rw [hx]
    apply correct
    simp only [getAtIndex_array, indexMulAdd_apply, index_apply, List.size_toArray,
      bind_ok, pure_eq_ok, ite_eq_left (Nat.le_of_lt ok), List.getElem?_toArray,
      List.getElem?_eq_getElem ok]
    rfl

theorem decimate_correct (factor : USize) (hr : 0 < factor.toNat) (xs : List Float32)
    (fits : (Spec.decimate factor.toNat xs).length ≤ cap) :
    Writes (Kernel.decimate backend factor (array (t := .f32) xs.toArray) (buffer .f32 cap))
      (Spec.decimate factor.toNat xs) := by
  simpa only [Kernel.decimate, List.map_id] using selectLast_correct (cap := cap) factor hr xs id id
    (fun _ _ _ h => h) (by simpa using fits)

theorem demodulate_correct (factor : USize) (hr : 0 < factor.toNat) (xs : List Float32)
    (fits : (Spec.demodulate factor.toNat xs).length ≤ cap) :
    Writes (Kernel.demodulate backend factor (array (t := .f32) xs.toArray) (buffer .f32 cap))
      (Spec.demodulate factor.toNat xs) := by
  unfold Kernel.demodulate Spec.demodulate
  apply selectLast_correct _ hr _ _ _ _ fits
  intro x s v hx
  simp only [gt_apply, lit_apply, hx, bind_ok, pure_eq_ok]
  change (if decide (v > 0) then Except.ok v else .ok 0) = _
  split <;> simp_all

end LeanGen.Examples.SDR.AmRadio
