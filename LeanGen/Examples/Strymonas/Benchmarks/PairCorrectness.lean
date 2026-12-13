import LeanGen.Semantics
import LeanGen.Examples.Strymonas.Benchmarks.Spec
import LeanGen.Examples.Strymonas.Benchmarks.Kernel

/-! Folds over nested loops and proofs relating row-major array indices to the list specifications. -/

set_option autoImplicit false

namespace LeanGen.Examples.Strymonas.Benchmarks

open Semantics (backend readElement)
open Kernel (Acc)

private def rows (f : Int32 → Int32 → Int32) (xs ys : List Int32) :=
  xs |>.flatMap fun x => ys |>.map (f x)

private theorem length_rows (f : Int32 → Int32 → Int32) (xs ys : List Int32) :
    (rows f xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [rows]
  | cons x xs ih => simpa [rows, Nat.succ_mul, Nat.add_comm] using ih

private def combine {α β γ : Type} (f : α → β → γ) (x : Option α) (y : Option β) : Option γ := do
  return f (← x) (← y)

private theorem read_combine {α β γ : Type} (f : α → β → γ) (x : Option α) (y : Option β) :
    readElement (combine f x y) = (do return f (← readElement x) (← readElement y)) := by
  cases x <;> cases y <;> rfl

private theorem get_zip {α β γ : Type} (f : α → β → γ) (xs : List α) (ys : List β) (i : Nat) :
    (xs.zipWith f ys)[i]? = combine f xs[i]? ys[i]? := by
  rw [List.getElem?_zipWith]
  cases xs[i]? <;> cases ys[i]? <;> rfl

private theorem get_rows (f : Int32 → Int32 → Int32) (xs ys : List Int32) (i : Nat) :
    (rows f xs ys)[i]? = combine f xs[i / ys.length]? ys[i % ys.length]? := by
  cases ys with
  | nil => induction xs <;> simp_all [rows, combine]
  | cons y ys =>
    let width := (y :: ys).length
    have pos : 0 < width := Nat.zero_lt_succ _
    induction xs generalizing i with
    | nil => simp [rows, combine]
    | cons x xs ih =>
      change ((List.map (f x) (y :: ys)) ++ rows f xs (y :: ys))[i]? =
        combine f (x :: xs)[i / width]? (y :: ys)[i % width]?
      rw [List.getElem?_append, List.length_map]
      split
      · rename_i h
        rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, List.getElem?_map]
        cases (y :: ys)[i]? <;> rfl
      · rename_i h
        obtain ⟨j, rfl⟩ : ∃ j, i = j + width := ⟨i - width, by omega⟩
        rw [Nat.add_div_right _ pos, Nat.add_mod_right, List.getElem?_cons_succ]
        simpa [width] using ih j

private theorem sumIndices_correct (values : List Int32) (count : backend.Exp Acc .index)
    (value : backend.Exp Acc .index → backend.Exp Acc .i32)
    (hlen : ∀ s, count s = .ok values.length)
    (hget : ∀ i x s, values[i]? = some x → value (fun _ => .ok i) s = .ok x) :
    Semantics.execute (Kernel.sumIndices backend count value) = .ok (Spec.sum values) := by
  change Semantics.execute (backend.withAccumulator (σ := .empty) (t := .i64) (fun _ => .ok 0) _) = _
  unfold Semantics.execute
  rw [Semantics.withAccumulator_eq_ok (Γ := .empty) (t := .i64) 0 _ () () (Spec.sum values) ?_]
  · rfl
  let loc : backend.Local Acc .i64 := Semantics.localOf Cde.Location.fst
  let body := fun i => backend.addAssign loc (backend.cast .i64 (value (fun _ => .ok i)))
  change (count (0, ()) >>= fun n => Semantics.loop body 0 (n - 0) (0, ())) = _
  rw [hlen]
  let update := fun (s : Acc.denote) (x : Int32) => (s.1 + x.toInt64, s.2)
  have loop := Semantics.loop_eq_foldl values body update (fun i x s h => by
    simp [body, loc, Cde.addAssign, hget i x s h, update]
    rfl) values 0 (0, ()) (by simp)
  have hfold := List.foldl_hom (fun a : Int64 => (a, ())) (g₁ := fun (a : Int64) (x : Int32) => a + x.toInt64)
    (g₂ := update) (l := values) (init := 0) (by intros; rfl)
  simpa [hfold, Spec.sum] using loop

private theorem sumRows_correct (xs ys : List Int32) (f : Int32 → Int32 → Int32)
    (op : backend.Exp Acc .i32 → backend.Exp Acc .i32 → backend.Exp Acc .i32)
    (hop : ∀ x y s, op (fun _ => .ok x) (fun _ => .ok y) s = .ok (f x y)) :
    Semantics.execute (Kernel.sumRows backend
      (Semantics.array (t := .i32) xs.toArray) (Semantics.array (t := .i32) ys.toArray) op) =
      .ok (Spec.sum (rows f xs ys)) := by
  let row := fun (a : Int64) x => ys |>.foldl (fun z y => z + (f x y).toInt64) a
  change Semantics.execute (backend.withAccumulator (σ := .empty) (t := .i64) (fun _ => .ok 0) _) = _
  unfold Semantics.execute
  rw [Semantics.withAccumulator_eq_ok (Γ := .empty) (t := .i64) 0 _ () () (xs |>.foldl row 0) ?_]
  · simp [row, rows, Spec.sum, List.foldl_flatMap, List.foldl_map]
  let update := fun (s : Acc.denote) x => (row s.1 x, s.2)
  let loc : backend.Local Acc .i64 := Semantics.localOf Cde.Location.fst
  let step := fun x y => backend.addAssign loc (backend.cast .i64 (op x y))
  have outer := Semantics.forArray_eq_foldl (Γ := Acc) (t := .i32) xs.toArray
    (fun x => backend.forArray (Semantics.array (t := .i32) ys.toArray) (step x)) update ?_ (0, ())
  · have hfold := List.foldl_hom (fun a : Int64 => (a, ())) (g₁ := row) (g₂ := update)
      (l := xs) (init := 0) (by intros; rfl)
    simpa only [List.foldl_toArray, hfold, Semantics.array] using outer
  intro x s
  let inner := fun (s : Acc.denote) y => (s.1 + (f x y).toInt64, s.2)
  have loop := Semantics.forArray_eq_foldl (Γ := Acc) (t := .i32) ys.toArray (step (fun _ => .ok x)) inner (fun y st => by
    simp [step, loc, Cde.addAssign, hop, inner]
    rfl) s
  have hfold := List.foldl_hom (fun a : Int64 => (a, s.2)) (g₁ := fun z y => z + (f x y).toInt64)
    (g₂ := inner) (l := ys) (init := s.1) (by intros; rfl)
  simpa only [List.foldl_toArray, hfold, update, row] using loop

theorem cart_correct (xs ys : List Int32) :
    Semantics.execute (Kernel.cart backend
      (Semantics.array (t := .i32) xs.toArray)
      (Semantics.array (t := .i32) ys.toArray)) = .ok (Spec.cart xs ys) :=
  sumRows_correct xs ys (· * ·) _ (by intros; rfl)

theorem flatMapAfterZipWith_correct (xs ys : List Int32) :
    Semantics.execute (Kernel.flatMapAfterZipWith backend
      (Semantics.array (t := .i32) xs.toArray) (Semantics.array (t := .i32) ys.toArray)) =
      .ok (Spec.flatMapAfterZipWith xs ys) := by
  simpa [Kernel.flatMapAfterZipWith, HAdd.hAdd, Add.add, Spec.flatMapAfterZipWith,
    List.zipWith_self, List.flatMap_map, rows] using
    sumRows_correct xs ys (fun x y => y + (x + x))
      (fun x y => backend.add y (backend.add x x)) (by intros; rfl)

theorem dotProduct_correct (xs ys : List Int32) :
    Semantics.execute (Kernel.dotProduct backend
      (Semantics.array (t := .i32) xs.toArray)
      (Semantics.array (t := .i32) ys.toArray)) = .ok (Spec.dotProduct xs ys) := by
  apply sumIndices_correct (xs.zipWith (· * ·) ys)
  · simp [List.length_zipWith]
  · intro i x s h
    simpa [get_zip, read_combine] using congrArg readElement h

theorem zipWithAfterFlatMap_correct (xs ys : List Int32) :
    Semantics.execute (Kernel.zipWithAfterFlatMap backend
      (Semantics.array (t := .i32) xs.toArray) (Semantics.array (t := .i32) ys.toArray)) =
      .ok (Spec.zipWithAfterFlatMap xs ys) := by
  apply sumIndices_correct (xs.zipWith (· + ·) (rows (fun x y => y + x) xs ys))
  · intro s
    simp [List.length_zipWith, length_rows, Cde.Dim.eval, Nat.min_comm]
  · intro i x s h
    cases hx : xs[i / ys.length]? <;> cases hy : ys[i % ys.length]? <;>
      simpa [Kernel.atPair, get_zip, get_rows, read_combine, readElement, hx, hy, HAdd.hAdd, Add.add]
        using congrArg readElement h

theorem flatMapTakeUpTo_correct (limit : Nat) (xs ys : List Int32) :
    Semantics.execute (Kernel.flatMapTakeUpTo backend (fun _ => .ok limit)
      (Semantics.array (t := .i32) xs.toArray) (Semantics.array (t := .i32) ys.toArray)) =
      .ok (Spec.flatMapTakeUpTo limit xs ys) := by
  apply sumIndices_correct ((rows (· * ·) xs ys).take limit)
  · intro s
    simp [List.length_take, length_rows, Cde.Dim.eval, Nat.min_comm]
  · intro i x s h
    rw [List.getElem?_take] at h
    split at h
    · simpa [Kernel.atPair, get_rows, read_combine, HMul.hMul, Mul.mul] using congrArg readElement h
    · contradiction

theorem flatMapTake_correct (xs ys : List Int32) :
    Semantics.execute (Kernel.flatMapTake backend
      (Semantics.array (t := .i32) xs.toArray)
      (Semantics.array (t := .i32) ys.toArray)) = .ok (Spec.flatMapTake xs ys) :=
  flatMapTakeUpTo_correct _ xs ys

theorem zipFlatFlatUpTo_correct (limit : Nat) (xs ys : List Int32) :
    Semantics.execute (Kernel.zipFlatFlatUpTo backend (fun _ => .ok limit)
      (Semantics.array (t := .i32) xs.toArray) (Semantics.array (t := .i32) ys.toArray)) =
      .ok (Spec.zipFlatFlatUpTo limit xs ys) := by
  apply sumIndices_correct (rows (· * ·) xs ys
    |>.zipWith (· + ·) (rows (· - ·) ys xs) |>.take limit)
  · intro s
    simp [List.length_take, List.length_zipWith, length_rows, Cde.Dim.eval,
      Nat.mul_comm ys.length, Nat.min_comm]
  · intro i x s h
    rw [List.getElem?_take] at h
    split at h
    · simpa [Kernel.atPair, get_zip, get_rows, read_combine, HAdd.hAdd, Add.add,
        HMul.hMul, Mul.mul, HSub.hSub, Sub.sub] using congrArg readElement h
    · contradiction

theorem zipFlatFlat_correct (xs ys : List Int32) :
    Semantics.execute (Kernel.zipFlatFlat backend
      (Semantics.array (t := .i32) xs.toArray)
      (Semantics.array (t := .i32) ys.toArray)) = .ok (Spec.zipFlatFlat xs ys) :=
  zipFlatFlatUpTo_correct _ xs ys

end LeanGen.Examples.Strymonas.Benchmarks
