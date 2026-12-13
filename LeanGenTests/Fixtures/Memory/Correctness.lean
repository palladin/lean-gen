import LeanGenTests.Fixtures.Memory.Kernel
import LeanGenTests.Fixtures.Memory.Spec
import LeanGen.Semantics.Proc
import Std.Tactic.BVDecide

set_option autoImplicit false

namespace LeanGenTests.Fixtures.Memory
open LeanGen

theorem pointNorm_correct (x y : UInt32) :
    Semantics.execute (Kernel.pointNorm Semantics.backend (fun _ => .ok x) (fun _ => .ok y)) =
      .ok (Spec.pointNorm x y) := rfl

theorem particleMoment_correct (args : UInt32 × UInt32 × Float32) :
    Semantics.evalKernel Kernel.particleMomentProc args =
      .ok (Spec.particleMoment args.1 args.2.1 args.2.2) := by
  rcases args with ⟨x, y, mass⟩
  rfl

private theorem square_loop {n : Nat} (xs : Vector UInt32 n)
    (step : Nat → Vector UInt32 n × Unit → Except Semantics.Fault (Unit × (Vector UInt32 n × Unit)))
    (update : ∀ i (hi : i < n) (ys : Vector UInt32 n),
      step i (ys, ()) = .ok ((), ys.set i (ys[i] * ys[i]), ()))
    (i remaining : Nat) (count : i + remaining = n) (ys : Vector UInt32 n)
    (visited : ∀ j : Fin n, ys[j] = if j.val < i then xs[j] * xs[j] else xs[j]) :
    Semantics.loop step i remaining (ys, ()) = .ok ((), xs.map (fun x => x * x), ()) := by
  induction remaining generalizing i ys with
  | zero =>
    have all : ys = xs.map (fun x => x * x) := by
      ext j hj
      simpa [show j < i by omega] using visited ⟨j, hj⟩
    simp [Semantics.loop, all]
  | succ left ih =>
    have hi : i < n := by omega
    simp only [Semantics.loop, update i hi, Semantics.bind_ok]
    apply ih (i + 1) (by omega)
    intro j
    by_cases same : i = j.val
    · subst i
      have cell : ys[j.val] = xs[j.val] := by simpa using visited j
      simp [cell]
    · have before : (j.val < i + 1) ↔ j.val < i := by omega
      simpa [same, before] using visited j

/-- Every word is updated once using UInt32 multiplication, and the count is returned as UInt64. -/
theorem squareInPlace_correct (xs : Array UInt32) :
    Semantics.runMutArray Kernel.squareInPlace xs =
      .ok ((Spec.squareInPlace xs).1.toUInt64, (Spec.squareInPlace xs).2) := by
  let step (i : Nat) (s : Vector UInt32 xs.size × Unit) : Except Semantics.Fault (Unit × _) :=
    if h : i < xs.size then .ok ((), s.1.set i (s.1[i] * s.1[i]), ()) else .error .outOfBounds
  have loop := square_loop xs.toVector step (fun i hi ys => by simp [step, hi]) 0 xs.size
    (Nat.zero_add _) xs.toVector (by simp)
  change ((Semantics.loop step 0 xs.size (xs.toVector, ()) >>= _) >>= _) = _
  rw [loop]
  rfl

theorem squareInPlace_spec (xs : Array UInt32) (fits : xs.size < 2 ^ 64) :
    (Semantics.runMutArray Kernel.squareInPlace xs).map (fun (n, ys) => (n.toNat, ys)) =
      .ok (Spec.squareInPlace xs) := by
  rw [squareInPlace_correct]
  simp [Except.map, Spec.squareInPlace, Nat.mod_eq_of_lt fits]

/-- Recover both observable values from the scalar ABI used by the kernel. -/
def unpack (result : UInt64) : UInt32 × UInt32 :=
  ((result >>> 32).toUInt32, result.toUInt32)

theorem retarget_correct (a b : UInt32) :
    (Semantics.execute (Kernel.retarget Semantics.backend (fun _ => .ok a) (fun _ => .ok b))).map
      unpack = .ok (Spec.retarget a b) := by
  change Except.ok (ε := Semantics.Fault) (unpack (a.toUInt64 * 4294967296 + b.toUInt64)) = _
  congr 1
  unfold unpack Spec.retarget
  apply Prod.ext <;> bv_decide

theorem inlineAt_correct (matrix : Vector (Vector UInt64 3) 2) (i : Fin 2) (j : Fin 3) :
    Semantics.execute (Kernel.inlineAt Semantics.backend (fun r c _ => .ok matrix[r][c])
      (fun _ => .ok i) (fun _ => .ok j)) = .ok (Spec.matrixAt matrix i j) := by
  have ofFn_ok {α : Type} {n : Nat} (f : Fin n → α) :
      Vector.ofFnM (fun k => Except.ok (ε := Semantics.Fault) (f k)) = .ok (Vector.ofFn f) :=
    Vector.ofFnM_pure
  simp [Kernel.inlineAt, Cde.newArray, Semantics.execute, Semantics.evalInitializer, ofFn_ok,
    Kernel.matrixAt, Spec.matrixAt]
  rfl

theorem matrixAt_correct (env : Cde.Dim.Env) {rows cols : Cde.Dim}
    (matrix : Vector (Vector UInt64 (cols.eval env)) (rows.eval env))
    (i : Fin (rows.eval env)) (j : Fin (cols.eval env)) :
    Semantics.executeWith env (u := .u64) (Kernel.matrixAt (Semantics.backendWith env) (σ := .empty) (m := rows) (n := cols)
      (fun _ => .ok matrix) (fun _ => .ok i) (fun _ => .ok j)) = .ok (Spec.matrixAt matrix i j) :=
  rfl

/-- Prefix sums of row lengths, including the final one-past-the-end offset. -/
def rowOffsets {α : Type} (rows : Array (Array α)) : Array Nat :=
  rows.toList |>.map Array.size |>.scanl (· + ·) 0 |>.toArray

private theorem rowOffsets_get {α : Type} (rows : Array (Array α)) (i : Nat) (h : i ≤ rows.size) :
    (rowOffsets rows)[i]? = some (rows.extract 0 i).flatten.size := by
  simp [rowOffsets, List.getElem?_scanl, h, ← List.sum_eq_foldl_nat, ← Array.sum_toList,
    List.extract_eq_take_drop]

/-- Meaning of a single segment of a supplied offset table. -/
private theorem raggedAt_segment (rows : Array (Array UInt64))
    (i : Fin rows.size) (j : Fin rows[i].size) (front back : Array UInt64)
    (offsets : Array Nat) (first : offsets[i.val]? = some front.size)
    (last : offsets[i.val + 1]? = some (front.size + rows[i].size)) :
    (Semantics.execute (Kernel.raggedAt Semantics.backend (Semantics.array (t := .u64) (front ++ rows[i] ++ back))
      (Semantics.array (t := .index) offsets) (fun _ => .ok i.val) (fun _ => .ok j.val))).map some =
      .ok (Spec.raggedAt rows i.val j.val) := by
  obtain ⟨index, firstEq⟩ := Array.getElem?_eq_some_iff.mp first
  obtain ⟨next, lastEq⟩ := Array.getElem?_eq_some_iff.mp last
  have remaining : j.val ≤ rows[i].size + back.size := by have := j.isLt; omega
  have address : front.size + j.val < front.size + (rows[i].size + back.size) := by
    have := j.isLt
    omega
  simp only [Fin.getElem_fin] at remaining address lastEq
  simp [Kernel.raggedAt,  Semantics.execute, index, next,
    Nat.min_eq_left (Nat.le_of_lt next), firstEq, lastEq, Except.map, Semantics.readElement,
    remaining, address, Spec.raggedAt, i.isLt]

/-- Flattening the rows and supplying their offsets preserves every valid nested lookup. -/
theorem raggedAt_correct (rows : Array (Array UInt64)) (i : Fin rows.size) (j : Fin rows[i].size) :
    (Semantics.execute (Kernel.raggedAt Semantics.backend (Semantics.array (t := .u64) rows.flatten)
      (Semantics.array (t := .index) (rowOffsets rows))
      (fun _ => .ok i.val) (fun _ => .ok j.val))).map some = .ok (Spec.raggedAt rows i.val j.val) := by
  have step : (rows.extract 0 (i.val + 1)).flatten = (rows.extract 0 i.val).flatten ++ rows[i] := by
    rw [Array.extract_succ_right (Nat.zero_lt_succ _) i.isLt, Array.flatten_push]
    rfl
  have split : rows.flatten =
      ((rows.extract 0 i.val).flatten ++ rows[i]) ++ (rows.extract (i.val + 1) rows.size).flatten := by
    rw [← step, ← Array.flatten_append, Array.extract_append_extract]
    simp [Nat.max_eq_right i.isLt]
  rw [split]
  apply raggedAt_segment
  · exact rowOffsets_get rows i.val (Nat.le_of_lt i.isLt)
  · simpa only [step, Array.size_append] using rowOffsets_get rows (i.val + 1) i.isLt

end LeanGenTests.Fixtures.Memory
