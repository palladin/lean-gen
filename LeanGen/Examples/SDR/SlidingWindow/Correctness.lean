import LeanGen.Examples.SDR.SlidingWindow.Spec
import LeanGen.Examples.SDR.SlidingWindow.Kernel
import LeanGen.Examples.ArrayCorrectness

set_option autoImplicit false

namespace LeanGen.Examples.SDR.SlidingWindow

open Semantics Output

variable {cap : Nat}

private theorem widen (x : Int32) : Int64.ofInt x.toInt = x.toInt64 := by
  rw [← Int32.toInt_toInt64, Int64.ofInt_toInt]

private theorem windowSum_ok (xs : List Int32) (s : (region .f64 cap).denote)
    (w i : Nat) (inside : i + w ≤ xs.length) :
    Kernel.windowSum backend (array (t := .i32) xs.toArray) w (fun _ => .ok i) s =
      .ok (Int64.ofInt ((((xs.map Int32.toInt).drop i).take w).sum)) := by
  induction w with
  | zero => simp [Kernel.windowSum]
  | succ w ih =>
    have hi : i + w < xs.length := by omega
    have read : backend.getAtIndex (array (t := .i32) xs.toArray)
        (backend.sizeOps.add (fun _ => .ok i) (backend.dim (.fixed w))
          (backend.dim (.fixed xs.toArray.size))) s = .ok xs[i+w] := by
      rw [getAtIndex_array]
      change (do
        let j ← (if i+w ≤ xs.length then Except.ok (i+w) else .error Fault.outOfBounds)
        readElement xs.toArray[j]?) = _
      rw [ite_eq_left (Nat.le_of_lt hi), bind_ok, List.getElem?_toArray, List.getElem?_eq_getElem hi]
      rfl
    rw [Kernel.windowSum, add_apply, cast_apply, read, ih (by omega),
      List.take_succ_eq_append_getElem (by simp; omega), List.sum_append,
      List.sum_singleton, List.getElem_drop, List.getElem_map, Int64.ofInt_add, widen]
    rfl

theorem averages_correct (width : USize) (hw : 0 < width.toNat) (xs : List Int32)
    (fits : (Spec.averages width.toNat (xs.map Int32.toInt) hw).length ≤ cap) :
    Writes (Kernel.averages backend width hw (array (t := .i32) xs.toArray) (buffer .f64 cap))
      (Spec.averages width.toNat (xs.map Int32.toInt) hw) := by
  apply writeArray_correct _ fits
  · intro s
    simp only [Spec.averages, List.length_map, List.length_range]
    simp only [indexMin_apply, index_apply, bind_ok, pure_eq_ok, Cde.Dim.eval, List.size_toArray]
    let skip := min (width.toNat - 1) xs.length
    change (if skip ≤ xs.length then Except.ok (xs.length - skip) else .error Fault.outOfBounds) = _
    rw [ite_eq_left (Nat.min_le_right ..)]
    unfold skip
    congr 1
    omega
  · intro i hi s
    unfold Spec.averages at hi ⊢
    rw [List.getElem_map, List.getElem_range]
    simp only [List.length_map, List.length_range] at hi
    rw [div_apply, cast_apply, windowSum_ok xs s width.toNat i (by omega)]
    rfl

private def odd (x : Int32) := x.toInt.tmod 2 == 1

private theorem odd_ok {σ : Cde.Region} (x : Int32) (s : σ.denote) :
    Kernel.isOdd backend (σ := σ) (fun _ => .ok x) s = .ok (odd x) := by
  change (if decide (0 < x) then Except.ok (x.toInt64.toUInt64.toUInt32 % 2 == 1)
    else .ok false) = Except.ok (odd x)
  by_cases h : 0 < x
  · rw [decide_eq_true h, ite_eq_left rfl, Except.ok.injEq, Bool.eq_iff_iff, beq_iff_eq,
      ← UInt32.toNat_inj, UInt32.toNat_mod, UInt64.toNat_toUInt32]
    have pos : 0 < x.toInt := by simpa [Int32.lt_iff_toInt_lt] using h
    unfold odd
    rw [beq_iff_eq, Int.tmod_eq_emod_of_nonneg (by omega)]
    have he := BitVec.toInt_emod_two_pow x.toInt64.toBitVec
    rw [Int64.toInt_toBitVec, Int64.toNat_toBitVec, Int32.toInt_toInt64] at he
    change x.toInt64.toUInt64.toNat % 2^32 % 2 = 1 ↔ x.toInt % 2 = 1
    omega
  · have neg : ¬ 0 < x.toInt := by simpa [Int32.lt_iff_toInt_lt] using h
    have le := Int.tmod_nonneg 2 (show 0 ≤ -x.toInt by omega)
    rw [Int.neg_tmod] at le
    simp [h, odd, show x.toInt.tmod 2 ≠ 1 by omega]

private def mean (a b x : Int32) : Float :=
  (a.toInt64 + (b.toInt64 + x.toInt64)).toFloat / 3

private theorem means_cons (a b x : Int32) (tail : List Int) :
    Spec.averages 3 (a.toInt :: b.toInt :: x.toInt :: tail) =
      mean a b x :: Spec.averages 3 (b.toInt :: x.toInt :: tail) := by
  unfold Spec.averages
  simp only [List.length_cons]
  rw [show tail.length + 1 + 1 + 1 + 1 - 3 = tail.length + 1 by omega,
    show tail.length + 1 + 1 + 1 - 3 = tail.length by omega, List.range_succ_eq_map]
  simp only [List.map_cons, List.drop_zero, List.take_succ_cons, List.take_zero, List.sum_cons,
    List.sum_nil, Int.add_zero, Int64.ofInt_add, widen, List.map_map, Function.comp_def,
    List.drop_succ_cons]
  rfl

variable {k : Cde.Scalar}

private abbrev history (k : Cde.Scalar) (cap : Nat) :=
  Cde.Region.local .i32 (.local .i32 (cursor k cap))

private abbrev Finish (k : Cde.Scalar) :=
  {τ : Cde.Region} → backend.Exp τ .index → backend.Exp τ .f64 → backend.Exp τ (.scalar k)

private abbrev step (cap : Nat) (op : Finish k) (x : Int32) :=
  Kernel.oddStep backend (σ := history k cap)
    (backend.weakenLocal (backend.weakenLocal (dest k cap)))
    (backend.weakenLocal (backend.weakenLocal (pos k cap)))
    (backend.weakenLocal (localOf Cde.Location.fst)) (localOf Cde.Location.fst)
    op (fun _ => .ok x)

private def Implements (op : Finish k) (f : Nat → Float → k.denote) : Prop :=
  ∀ {σ : Cde.Region} (i : backend.Exp σ .index) (m : backend.Exp σ .f64) (s : σ.denote)
    (j : Nat) (v : Float), i s = .ok j → m s = .ok v → op i m s = .ok (f j v)

private theorem step_emit (op : Finish k) (f : Nat → Float → k.denote)
    (correct : Implements op f) (init : Vector k.denote cap) (pre : List k.denote)
    (a b x : Int32) (hx : odd x = true) (ha : a ≠ 0) (lt : pre.length < cap) :
    step cap op x (b,a,written init pre) =
      .ok ((), x,b,written init (pre ++ [f (pre.length+1) (mean a b x)])) := by
  let out := backend.weakenLocal (τ := .i32) (backend.weakenLocal (τ := .i32) (dest k cap))
  let p := backend.weakenLocal (τ := .i32) (backend.weakenLocal (τ := .i32) (pos k cap))
  let i := backend.indexNext (backend.dref p) (backend.dim (.fixed cap))
  let v := Kernel.mean3 backend (σ := history k cap)
    (fun s => .ok s.2.1) (fun s => .ok s.1) (fun _ => .ok x)
  let y := f (pre.length+1) (mean a b x)
  have he : emitCell backend out p (op i v) (b,a,written init pre) =
      .ok ((),b,a,written init (pre ++ [y])) := by
    simp only [written, filled_snoc init pre y lt, List.length_append, List.length_singleton]
    apply emitCell_correct _ _ _ _ (b,a,pre.length,(filled init pre).set pre.length y lt, ()) _ lt
      rfl _ rfl rfl
    change (do
      let z ← op i v (b,a,written init pre)
      return ((),b,a,pre.length,(filled init pre).set pre.length z lt, ())) = _
    have hop : op i v (b,a,written init pre) = .ok y :=
      correct i v _ (pre.length+1) (mean a b x) (congrArg Except.ok (Nat.min_eq_left lt)) rfl
    rw [hop]
    rfl
  change (do
    let yes ← Kernel.isOdd backend (σ := history k cap) (fun _ => .ok x) (b,a,written init pre)
    if yes then
      let (_,s) ← (if a == 0 then Except.ok ((), b,a,written init pre)
        else emitCell backend out p (op i v) (b,a,written init pre))
      return ((),x,s.1,s.2.2)
    else return ((),b,a,written init pre)) = _
  simp only [odd_ok, hx, bind_ok, ite_true, beq_iff_eq, ite_eq_right ha, he, pure_eq_ok]
  rfl

private theorem step_skip (op : Finish k) (a b x : Int32) (s : (cursor k cap).denote)
    (hx : odd x = false) : step cap op x (b,a,s) = .ok ((),b,a,s) := by
  unfold step Kernel.oddStep
  rw [Output.if_apply, odd_ok, hx]
  rfl

private theorem step_fill (op : Finish k) (b x : Int32) (s : (cursor k cap).denote)
    (hx : odd x = true) : step cap op x (b,0,s) = .ok ((),x,b,s) := by
  unfold step Kernel.oddStep
  rw [Output.if_apply, odd_ok, hx]
  rfl

private def pending (a b : Int32) (xs : List Int32) : List Float :=
  let prior := if a == 0 then (if b == 0 then [] else [b.toInt]) else [a.toInt, b.toInt]
  Spec.averages 3 (prior ++ ((xs.filter odd).map Int32.toInt))

private def outputs (f : Nat → Float → k.denote) (start : Nat) (means : List Float) :=
  (means.zipIdx start).map fun (m,i) => f i m

private theorem walk_ok (op : Finish k) (f : Nat → Float → k.denote) (correct : Implements op f)
    (init : Vector k.denote cap) (xs : List Int32) (pre : List k.denote) (a b : Int32)
    (hist : b = 0 → a = 0)
    (fits : (pre ++ outputs (k := k) f (pre.length+1) (pending a b xs)).length ≤ cap) :
    ∃ c d : Int32, walk (step cap op) xs (b,a,written init pre) =
      .ok ((), c,d,written init (pre ++ outputs (k := k) f (pre.length+1) (pending a b xs))) := by
  induction xs generalizing a b pre with
  | nil =>
    have empty : pending a b [] = [] := by
      unfold pending
      split <;> try split
      all_goals simp [Spec.averages]
    exact ⟨b,a,by simp [walk, empty, outputs]⟩
  | cons x xs ih =>
    cases hx : odd x with
    | false =>
      have skip : pending a b (x :: xs) = pending a b xs := by simp [pending, hx]
      rw [skip] at fits ⊢
      simp only [walk, step_skip op a b x _ hx, bind_ok]
      exact ih pre a b hist fits
    | true =>
      have ne : x ≠ 0 := by intro h; subst x; contradiction
      by_cases ha : a = 0
      · subst a
        have fill : pending 0 b (x :: xs) = pending b x xs := by
          by_cases hb : b = 0 <;> simp [pending, hx, ne, hb]
        rw [fill] at fits ⊢
        simp only [walk, step_fill op b x _ hx, bind_ok]
        exact ih pre b x (fun h => False.elim (ne h)) fits
      · have hb : b ≠ 0 := mt hist ha
        have emit : pending a b (x :: xs) = mean a b x :: pending b x xs := by
          simp [pending, hx, ha, hb, means_cons]
        let y := f (pre.length+1) (mean a b x)
        have more : pre ++ outputs (k := k) f (pre.length+1) (pending a b (x :: xs)) =
            (pre ++ [y]) ++ outputs (k := k) f ((pre ++ [y]).length+1) (pending b x xs) := by
          simp [emit, outputs, y, List.zipIdx_cons]
        rw [more] at fits ⊢
        have lt : pre.length < cap := by simp at fits; omega
        simp only [walk, step_emit op f correct init pre a b x hx ha lt, bind_ok]
        exact ih _ b x (fun h => False.elim (ne h)) fits

private abbrev oddMeans (xs : List Int32) :=
  xs |>.map Int32.toInt |>.filter (fun x => x.tmod 2 == 1) |> Spec.averages 3

private theorem oddWindows_correct (xs : List Int32) (op : Finish k) (f : Nat → Float → k.denote)
    (correct : Implements op f)
    (fits : (outputs (k := k) f 1 (oddMeans xs)).length ≤ cap) :
    Writes (Kernel.oddWindows backend (array (t := .i32) xs.toArray) (buffer k cap) op)
      (outputs (k := k) f 1 (oddMeans xs)) := by
  apply withOutput_written _ fits
  intro init
  have eq : pending 0 0 xs = oddMeans xs := by
    simp [pending, oddMeans, List.filter_map, Function.comp_def]
    rfl
  obtain ⟨c,d,h⟩ := walk_ok op f correct init xs [] 0 0 (fun _ => rfl) (by simpa [eq] using fits)
  simp only [eq, List.nil_append, written, List.length_nil, filled_nil] at h
  simp only [withLocal_apply, lit_apply, bind_ok, forArray]
  change (do
    let u ← (do
      let r ← walk (step cap op) xs ((0 : Int32),0,0,init,())
      return ((), r.2.2))
    return ((),u.2.2)) = _
  rw [h]
  rfl

/-- Reconstruct the one-based indices from the positions in the result buffer. -/
theorem scaledOdd_indices (xs : List Int) :
    (((Spec.scaledOdd xs).map Prod.snd).zipIdx 1).map Prod.swap = Spec.scaledOdd xs := by
  unfold Spec.scaledOdd
  let ys := Spec.averages 3 (xs.filter fun x => x.tmod 2 == 1)
  change (((ys.zipIdx 1 |>.map fun (m,i) => (i,m * 3)).map Prod.snd).zipIdx 1).map Prod.swap =
    (ys.zipIdx 1 |>.map fun (m,i) => (i,m * 3))
  clear_value ys
  generalize (1 : Nat) = start
  induction ys generalizing start with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.zipIdx_cons, List.map_cons]
    rw [ih]
    rfl

theorem scaledOdd_correct (xs : List Int32)
    (fits : (Spec.scaledOdd (xs.map Int32.toInt)).length ≤ cap) :
    Writes (Kernel.scaledOdd backend (array (t := .i32) xs.toArray) (buffer .f64 cap))
      ((Spec.scaledOdd (xs.map Int32.toInt)).map Prod.snd) := by
  unfold Kernel.scaledOdd Spec.scaledOdd
  rw [List.map_map]
  refine oddWindows_correct (k := .f64) xs _ (fun _ m => m * 3) ?_ (by
    simp only [Spec.scaledOdd, List.length_map, List.length_zipIdx] at fits
    simp only [outputs, List.length_map, List.length_zipIdx]
    exact fits)
  intro σ i m s j v _ hv
  dsimp only
  rw [mul_apply, hv]
  rfl

/-- The caller recovers the original indexed pairs using just the returned length. -/
theorem scaledOdd_result (xs : List Int32) (init : Vector Float cap) (bound : cap < UInt64.size)
    (fits : (Spec.scaledOdd (xs.map Int32.toInt)).length ≤ cap) :
    (result (Kernel.scaledOdd backend (array (t := .i32) xs.toArray) (buffer .f64 cap)) init
      |>.map fun ys => (ys.zipIdx 1).map Prod.swap) = .ok (Spec.scaledOdd (xs.map Int32.toInt)) := by
  rw [(scaledOdd_correct xs fits).result_eq bound init]
  exact congrArg Except.ok (scaledOdd_indices _)

theorem indexedOdd_correct (xs : List Int32)
    (fits : (Spec.indexedOdd (xs.map Int32.toInt)).length ≤ cap) :
    Writes (Kernel.indexedOdd backend (array (t := .i32) xs.toArray) (buffer .i64 cap))
      ((Spec.indexedOdd (xs.map Int32.toInt)).map Int64.ofInt) := by
  unfold Kernel.indexedOdd Spec.indexedOdd
  rw [List.map_map]
  refine oddWindows_correct (k := .i64) xs _
    (fun i m => Int64.ofInt (100 * (i : Int) + m.toInt64.toInt)) ?_ ?_
  · intro σ i m s j v hi hv
    dsimp only
    rw [add_apply, mul_apply, cast_apply, hi, cast_apply, hv,
      Int64.ofInt_add, Int64.ofInt_mul, Int64.ofInt_toInt, Int64.ofInt_eq_ofNat]
    rfl
  · simp only [Spec.indexedOdd, List.length_map, List.length_zipIdx] at fits
    simp only [outputs, List.length_map, List.length_zipIdx]
    exact fits

/-- Signed decoding recovers each unbounded integer when the printed values fit. -/
theorem indexedOdd_result (xs : List Int32) (init : Vector Int64 cap) (bound : cap < UInt64.size)
    (fits : (Spec.indexedOdd (xs.map Int32.toInt)).length ≤ cap)
    (range : ∀ z ∈ Spec.indexedOdd (xs.map Int32.toInt), -2^63 ≤ z ∧ z < 2^63) :
    (result (Kernel.indexedOdd backend (array (t := .i32) xs.toArray) (buffer .i64 cap)) init
      |>.map fun ys => ys.map Int64.toInt) = .ok (Spec.indexedOdd (xs.map Int32.toInt)) := by
  rw [(indexedOdd_correct xs fits).result_eq bound init]
  apply congrArg Except.ok
  dsimp only
  rw [List.map_map]
  refine Eq.trans ?_ (List.map_id _)
  apply List.map_congr_left
  intro z hz
  exact Int64.toInt_ofInt_of_le (range z hz).1 (range z hz).2

end LeanGen.Examples.SDR.SlidingWindow
