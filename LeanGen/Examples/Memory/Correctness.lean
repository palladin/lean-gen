import LeanGen.Examples.Memory.Kernel
import LeanGen.Examples.Memory.Spec
import LeanGen.Semantics
import Std.Tactic.BVDecide

set_option autoImplicit false

namespace LeanGen.Examples.Memory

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
  simp [Kernel.inlineAt, Semantics.execute, Semantics.evalInitializer, ofFn_ok,
    Kernel.matrixAt, Spec.matrixAt]
  rfl

theorem matrixAt_correct (env : Cde.Dim.Env) {rows cols : Cde.Dim}
    (matrix : Vector (Vector UInt64 (cols.eval env)) (rows.eval env))
    (i : Fin (rows.eval env)) (j : Fin (cols.eval env)) :
    Semantics.executeWith env (u := .u64) (Kernel.matrixAt (Semantics.backendWith env) (σ := .closed) (m := rows) (n := cols)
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

end LeanGen.Examples.Memory
