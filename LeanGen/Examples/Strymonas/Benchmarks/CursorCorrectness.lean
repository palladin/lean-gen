import LeanGen.Semantics
import LeanGen.Examples.Strymonas.Benchmarks.Spec
import LeanGen.Examples.Strymonas.Benchmarks.Kernel

/-! Total correctness of the two cursor loops. Filtering decreases the number of unread words.
Decoding consumes one bit from each remaining decoded suffix on every iteration. -/

set_option autoImplicit false

namespace LeanGen.Examples.Strymonas.Benchmarks

open Semantics (backend)

private abbrev here (home : Cde.Region) (t : Cde.Ty) : backend.Local (.local t home) t :=
  ⟨.local t home, .here, fun _ => .ok Cde.Location.fst⟩

private abbrev outer {t : Cde.Ty} {σ : Cde.Region} {τ : Cde.Ty} (loc : backend.Local σ t) :
    backend.Local (.local τ σ) t := backend.weakenLocal loc

private abbrev total := here .empty .i64
private abbrev cursorRegion : Nat → Cde.Region
  | 0 => .local .i64 .empty
  | n + 1 => .local .index (cursorRegion n)
private abbrev cursor (n : Nat) := here (cursorRegion n) .index

attribute [local simp] Cde.dref Cde.assign Cde.withLocal Cde.weakenLocal Semantics.localOf
  Cde.Suffix.location

private abbrev filterAt (xs ys : List Int32) :=
  Kernel.filterLoop (σ := cursorRegion 2) backend
    (Semantics.array (t := .i32) xs.toArray) (Semantics.array (t := .i32) ys.toArray)
    (outer (outer total)) (outer (cursor 0)) (cursor 1)

private def filteredSum (xs ys : List Int32) (a : Int64) :=
  xs
    |>.filter (· > 7)
    |>.zipWith (· + ·) (ys |>.filter (· > 5))
    |>.foldl (fun acc x => acc + x.toInt64) a

private theorem filterAt_correct (xs ys : List Int32) (i j : Nat) (a : Int64) :
    ∃ i' j', filterAt xs ys (j, i, a, ()) =
      .ok ((), j', i', filteredSum (xs.drop i) (ys.drop j) a, ()) := by
  by_cases hi : i < xs.length
  · by_cases hj : j < ys.length
    · have hcond : backend.and
          (backend.indexLt (backend.dref (outer (cursor 0))) (backend.dim (.fixed xs.length)))
          (backend.indexLt (backend.dref (cursor 1)) (backend.dim (.fixed ys.length)))
          (j, i, a, ()) = .ok true := by simp [hi, hj]
      have ni : min (i + 1) xs.length = i + 1 := Nat.min_eq_left hi
      have nj : min (j + 1) ys.length = j + 1 := Nat.min_eq_left hj
      by_cases hx : xs[i] > 7
      · by_cases hy : ys[j] > 5
        · obtain ⟨u, v, h⟩ := filterAt_correct xs ys (i+1) (j+1) (a + (xs[i] + ys[j]).toInt64)
          refine ⟨u, v, ?_⟩
          apply (Semantics.whileLoop_step _ _ _ (j+1, i+1, a + (xs[i] + ys[j]).toInt64, ()) hcond ?_).trans
          · change filterAt xs ys (j+1, i+1, a + (xs[i] + ys[j]).toInt64, ()) = _
            simpa only [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hj,
              filteredSum, List.filter_cons, decide_eq_true hx, decide_eq_true hy,
              List.zipWith_cons_cons, List.foldl_cons, ↓reduceIte] using h
          · simp [Cde.addAssign, Kernel.advance, hi, hj, hx, hy, ni, nj]
            rfl
        · obtain ⟨u, v, h⟩ := filterAt_correct xs ys i (j+1) a
          refine ⟨u, v, ?_⟩
          apply (Semantics.whileLoop_step _ _ _ (j+1, i, a, ()) hcond ?_).trans
          · change filterAt xs ys (j+1, i, a, ()) = _
            simpa only [List.drop_eq_getElem_cons hj, filteredSum, List.filter_cons,
              decide_eq_false hy, Bool.false_eq_true, ↓reduceIte] using h
          · simp [Kernel.advance, hi, hj, hx, hy, nj]
      · obtain ⟨u, v, h⟩ := filterAt_correct xs ys (i+1) j a
        refine ⟨u, v, ?_⟩
        apply (Semantics.whileLoop_step _ _ _ (j, i+1, a, ()) hcond ?_).trans
        · change filterAt xs ys (j, i+1, a, ()) = _
          simpa only [List.drop_eq_getElem_cons hi, filteredSum, List.filter_cons,
            decide_eq_false hx, Bool.false_eq_true, ↓reduceIte] using h
        · simp [Kernel.advance, hi, hx, ni]
    · refine ⟨i, j, ?_⟩
      simp only [List.drop_eq_nil_of_le (Nat.le_of_not_gt hj), filteredSum, List.filter_nil,
        List.zipWith_nil_right, List.foldl_nil]
      apply Semantics.whileLoop_stop
      simp [Kernel.bothInBounds, hi, hj]
  · refine ⟨i, j, ?_⟩
    simp only [List.drop_eq_nil_of_le (Nat.le_of_not_gt hi), filteredSum, List.filter_nil,
      List.zipWith_nil_left, List.foldl_nil]
    apply Semantics.whileLoop_stop
    simp [Kernel.bothInBounds, hi]
termination_by (xs.length - i) + (ys.length - j)
decreasing_by all_goals omega

theorem zipFilterFilter_correct (xs ys : List Int32) :
    Semantics.execute (Kernel.zipFilterFilter backend
      (Semantics.array (t := .i32) xs.toArray) (Semantics.array (t := .i32) ys.toArray)) =
      .ok (Spec.zipFilterFilter xs ys) := by
  obtain ⟨i, j, h⟩ := filterAt_correct xs ys 0 0 0
  simp [Semantics.execute, Kernel.zipFilterFilter]
  change (do let s ← filterAt xs ys (0, 0, 0, ()); return s.2.2.2.1) = _
  rw [h]
  simp [filteredSum, Spec.zipFilterFilter, Spec.sum]

private def block (b : UInt8) : List Bool :=
  List.replicate b.toNat false ++ (if b == 255 then [] else [true])

private def width (b : UInt8) := min (b.toNat + 1) 255

private theorem width_pos (b : UInt8) : 0 < width b := by unfold width; omega

private theorem length_block (b : UInt8) : (block b).length = width b := by
  by_cases h : b = 255
  · simp only [block, h, beq_self_eq_true, ↓reduceIte, List.append_nil, List.length_replicate]
    rfl
  · have ne : b.toNat ≠ 255 := fun eq => h ((UInt8.toNat_inj (a := b) (b := 255)).mp eq)
    have := b.toNat_lt
    simp [block, width, h, Nat.min_eq_left (show b.toNat + 1 ≤ 255 by omega)]

private theorem get_block (b : UInt8) (o : Nat) (ho : o < (block b).length) :
    (block b)[o] = (o == b.toNat) := by
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem ho]
  by_cases h : o < b.toNat
  · simp [block, List.getElem?_append, h, Nat.ne_of_lt h]
  · have bound := ho
    rw [length_block] at bound
    have eq : o = b.toNat := by unfold width at bound; omega
    subst o
    by_cases full : b = 255
    · have eq : b.toNat = 255 := congrArg UInt8.toNat full
      unfold width at bound
      omega
    · simp [block, full]

/-- The suffix represented by a byte cursor and a bit offset in that byte. -/
private def bitsRemaining (bytes : List UInt8) (i o : Nat) :=
  RunLengthEncoding.Spec.decode (bytes.drop i) |>.drop o

/-- A live cursor always points at a bit of its current byte. -/
private def validOffset (bytes : List UInt8) (i o : Nat) :=
  ∀ b, bytes[i]? = some b → o < width b

private def nextBit (i o : Nat) (b : UInt8) : Nat × Nat :=
  if o + 1 = width b then (i + 1, 0) else (i, o + 1)

private theorem bits_cons (bytes : List UInt8) (i o : Nat) (hi : i < bytes.length)
    (valid : validOffset bytes i o) :
    let next := nextBit i o bytes[i]
    validOffset bytes next.1 next.2 ∧
      bitsRemaining bytes i o = (o == bytes[i].toNat) :: bitsRemaining bytes next.1 next.2 := by
  have ho := valid bytes[i] (List.getElem?_eq_getElem hi)
  have bound : o < (block bytes[i]).length := by simpa [length_block] using ho
  have view : ∀ k, bitsRemaining bytes i k =
      (block bytes[i] ++ RunLengthEncoding.Spec.decode (bytes.drop (i+1))).drop k := by
    intro k
    unfold bitsRemaining
    rw [List.drop_eq_getElem_cons hi]
    rfl
  rw [view o, List.drop_append_of_le_length (Nat.le_of_lt bound), List.drop_eq_getElem_cons bound,
    get_block, List.cons_append]
  by_cases last : o + 1 = width bytes[i]
  · simp only [nextBit, last, ↓reduceIte]
    constructor
    · intro b _; exact width_pos b
    · simp [bitsRemaining, length_block]
  · simp only [nextBit, last, ↓reduceIte]
    constructor
    · intro b hb
      rw [List.getElem?_eq_getElem hi] at hb
      cases hb
      omega
    · rw [view, List.drop_append_of_le_length (by omega)]

/-- The driver represents each logical byte as a signed 32-bit array element. -/
def byteWord (b : UInt8) : Int32 := b.toUInt32.toInt32

private theorem byteWord_cast (b : UInt8) :
    Cde.Scalar.convert .i32 .u8 (byteWord b) = b := by
  change b.toUInt32.toInt32.toInt64.toUInt64.toUInt8 = b
  simp [← UInt8.toBitVec_inj]
  ext i hi
  simp [BitVec.getElem_signExtend, show i < 32 by omega, show i < 64 by omega, hi]

private abbrev DecodeState := Nat × Nat × Nat × Nat × Int64 × Unit

private noncomputable abbrev decodeAt (xs ys : List UInt8) : Semantics.Stm DecodeState .unit :=
  Kernel.decodeLoop (σ := cursorRegion 4) backend
    (Semantics.array (t := .i32) (xs.map byteWord).toArray)
    (Semantics.array (t := .i32) (ys.map byteWord).toArray)
    (outer (outer (outer (outer total)))) (outer (outer (outer (cursor 0)))) (outer (outer (cursor 1)))
    (outer (cursor 2)) (cursor 3)

private def orCount (xs ys : List Bool) : Int64 :=
  Int64.ofNat ((xs.zipWith (· || ·) ys).count true)

private theorem orCount_cons (x y : Bool) (xs ys : List Bool) :
    orCount (x :: xs) (y :: ys) = (if x || y then 1 else 0) + orCount xs ys := by
  cases x <;> cases y <;> simp [orCount, Int64.ofNat_add, Int64.add_comm]

private noncomputable abbrev decodeStepAt (xs ys : List UInt8) : Semantics.Stm DecodeState .unit :=
  Kernel.decodeStep (σ := cursorRegion 4) backend
    (Semantics.array (t := .i32) (xs.map byteWord).toArray)
    (Semantics.array (t := .i32) (ys.map byteWord).toArray)
    (outer (outer (outer (outer total)))) (outer (outer (outer (cursor 0)))) (outer (outer (cursor 1)))
    (outer (cursor 2)) (cursor 3)

private theorem decodeStep_correct (xs ys : List UInt8) (i j u v : Nat) (a : Int64)
    (hi : i < xs.length) (hj : j < ys.length)
    (hu : u < width xs[i]) (hv : v < width ys[j]) :
    let l := nextBit i u xs[i]
    let r := nextBit j v ys[j]
    let hit := (u == xs[i].toNat) || (v == ys[j].toNat)
    decodeStepAt xs ys (v, u, j, i, a, ()) =
      .ok ((), r.2, l.2, r.1, l.1, a + (if hit then 1 else 0), ()) := by
  have lu : min (u+1) 255 = u+1 := Nat.min_eq_left (by unfold width at hu; omega)
  have rv : min (v+1) 255 = v+1 := Nat.min_eq_left (by unfold width at hv; omega)
  have ni : min (i+1) xs.length = i+1 := Nat.min_eq_left hi
  have nj : min (j+1) ys.length = j+1 := Nat.min_eq_left hj
  have cap (b : UInt8) : min (width b) 255 = width b := Nat.min_eq_left (Nat.min_le_right _ _)
  cases leftBit : (u == xs[i].toNat) <;> cases rightBit : (v == ys[j].toNat) <;>
    by_cases lx : u+1 = width xs[i] <;> by_cases ry : v+1 = width ys[j] <;>
    simp [-beq_iff_eq, decodeStepAt, Kernel.decodeStep, Kernel.advanceBit, Kernel.advance, Cde.addAssign, byteWord_cast,
      hi, hj, lu, rv, ni, nj, ← width.eq_def, nextBit, cap, lx, ry, leftBit, rightBit] <;>
    simp [rv, nj, cap, lx, ry]

private theorem decodeAt_correct (xs ys : List UInt8) (i j u v : Nat) (a : Int64)
    (hu : validOffset xs i u) (hv : validOffset ys j v) :
    ∃ i' j' u' v', decodeAt xs ys (v, u, j, i, a, ()) =
      .ok ((), v', u', j', i', a + orCount (bitsRemaining xs i u) (bitsRemaining ys j v), ()) := by
  by_cases hi : i < xs.length
  · by_cases hj : j < ys.length
    · let l := nextBit i u xs[i]
      let r := nextBit j v ys[j]
      let hit := (u == xs[i].toNat) || (v == ys[j].toNat)
      have ⟨hl, leftBits⟩ := bits_cons xs i u hi hu
      have ⟨hr, rightBits⟩ := bits_cons ys j v hj hv
      obtain ⟨ii, jj, uu, vv, h⟩ := decodeAt_correct xs ys l.1 r.1 l.2 r.2
        (a + (if hit then 1 else 0)) hl hr
      refine ⟨ii, jj, uu, vv, ?_⟩
      apply (Semantics.whileLoop_step _ _ _ (r.2, l.2, r.1, l.1, a + (if hit then 1 else 0), ())
        (by simp [Kernel.bothInBounds, hi, hj])
        (decodeStep_correct xs ys i j u v a hi hj
          (hu _ (List.getElem?_eq_getElem hi)) (hv _ (List.getElem?_eq_getElem hj)))).trans
      change decodeAt xs ys _ = _
      rw [leftBits, rightBits, orCount_cons, ← Int64.add_assoc]
      exact h
    · refine ⟨i, j, u, v, ?_⟩
      simp only [bitsRemaining, List.drop_eq_nil_of_le (Nat.le_of_not_gt hj), orCount,
        RunLengthEncoding.Spec.decode, List.flatMap_nil, List.drop_nil, List.zipWith_nil_right,
        List.count_nil, show Int64.ofNat 0 = 0 from rfl, Int64.add_zero]
      apply Semantics.whileLoop_stop
      simp [Kernel.bothInBounds, hi, hj]
  · refine ⟨i, j, u, v, ?_⟩
    simp only [bitsRemaining, List.drop_eq_nil_of_le (Nat.le_of_not_gt hi), orCount,
      RunLengthEncoding.Spec.decode, List.flatMap_nil, List.drop_nil, List.zipWith_nil_left,
      List.count_nil, show Int64.ofNat 0 = 0 from rfl, Int64.add_zero]
    apply Semantics.whileLoop_stop
    simp [Kernel.bothInBounds, hi]
termination_by (bitsRemaining xs i u).length
decreasing_by rw [leftBits]; exact Nat.lt_succ_self _

theorem decoding_correct (xs ys : List UInt8) :
    Semantics.execute (Kernel.decoding backend
      (Semantics.array (t := .i32) (xs.map byteWord).toArray)
      (Semantics.array (t := .i32) (ys.map byteWord).toArray)) = .ok (Spec.decoding xs ys) := by
  obtain ⟨i, j, u, v, h⟩ := decodeAt_correct xs ys 0 0 0 0 0
    (fun b _ => width_pos b) (fun b _ => width_pos b)
  simp [Semantics.execute, Kernel.decoding]
  change (do let s ← decodeAt xs ys (0, 0, 0, 0, 0, ()); return s.2.2.2.2.2.1) = _
  rw [h]
  simp [bitsRemaining, orCount, Spec.decoding]

end LeanGen.Examples.Strymonas.Benchmarks
