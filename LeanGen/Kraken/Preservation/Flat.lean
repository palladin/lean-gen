import LeanGen.Kraken.Preservation.Binder

/-! A row-major view of arbitrarily nested initializer operands. -/

set_option autoImplicit false
namespace LeanGen.AArch64
namespace Preservation

open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)
open AArch64Cde (kernelOperations operand expressionAction statementAction resultAction)

variable {env : Dim.Env} {R S : Relation env} {g : World} {s u z : BuildState} {w : Words}
    {σ : Region} {t : Ty} {d : MachineData}

variable {st : σ.denoteIn env} {w' : Words} {off n : Nat} {x : t.denoteIn env}
    {dim : Dim} {xs : (Ty.array dim t).denoteIn env}

variable {vs : Array Slot}

/-- Copying these live operands in order establishes the storage relation for
the entire source value, at any starting offset. -/
structure Flat (env : Dim.Env) (g : World) (s : BuildState) (w : Words)
    (t : Ty) (x : t.denoteIn env) (vs : Array Slot) : Prop where
  length : vs.size = cellCount env t
  ready (i : Fin vs.size) : Earlier s vs[i] ∧ ∃ raw, Holds g.c w vs[i] raw
  storage {w' : Words} (off : Nat)
    (copied : ∀ i : Fin vs.size, ∃ raw, Holds g.c w vs[i] raw ∧
      Encoded w' (off + i.val * (leafType t).bytes) (leafType t).bytes raw) :
    Stored env g w' t x off

theorem Kept.symm (h : Kept s w w') : Kept s w' w := fun i lt => (h i lt).symm

theorem Flat.keep (h : Flat env g s w t x vs) (e : Extends s u) (k : Kept s w w') :
    Flat env g u w' t x vs := by
  refine ⟨h.length,?_,?_⟩
  · intro j
    obtain ⟨early,v,read⟩ := h.ready j
    exact ⟨early.mono e.size,v,read.kept early k⟩
  · intro _ off copied
    apply h.storage
    intro j
    obtain ⟨v,read,enc⟩ := copied j
    exact ⟨v,read.kept (h.ready _).1 k.symm,enc⟩

theorem Holds.unique {c : Activation} {i : Slot} {v v' : UInt64}
    (l : Holds c w i v) (r : Holds c w i v') : v = v' := by
  cases l with
  | lit => cases r; rfl
  | addr => cases r; rfl
  | @slot j lt =>
    generalize h : j*8 = off at r
    cases r with
    | @slot k le => rw [show j = k by omega]

theorem Flat.value [v : Cde.ByValue t] {i : Slot} {raw : UInt64}
    (early : Earlier s i) (read : Holds g.c w i raw) (rep : Raw env g t x raw) :
    Flat env g s w t x #[i] := by
  refine ⟨by cases v <;> rfl,?_,?_⟩
  · intro j
    have eq : j = 0 := Fin.ext (by change j.val = 0; have lt : j.val < 1 := j.isLt; omega)
    subst j
    exact ⟨early,raw,read⟩
  · intro w' off copied
    obtain ⟨other,read',atCell⟩ := copied 0
    obtain rfl := read.unique read'
    rw [stored_value]
    exact ⟨_,rep,by simpa only [Fin.val_zero,Nat.zero_mul,Nat.add_zero,(byValue_layout (t := t) (env := env)).2] using atCell⟩

private theorem take_bytes {n m : Nat} (le : n ≤ m) (v : Int) :
    (Int.toBytes m v).take n = Int.toBytes n v := by
  induction n generalizing m v with
  | zero => rfl
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m => simp [Int.toBytes, ih (Nat.le_of_succ_le_succ le)]

/-- A narrow field reads the low bytes of the word written by the initializer. -/
theorem Encoded.narrow {v : UInt64} (h : Encoded w off 8 v) (le : n ≤ 8) :
    Encoded w off n v := by
  unfold Encoded localBytes at *
  rw [storeValue_bytes] at h ⊢
  have eq := congrArg (List.take n) h
  simpa only [List.take_take, Nat.min_eq_left le, Nat.min_eq_right le, take_bytes le] using eq

theorem Flat.inline (h : Flat env g s w t x vs) (a : Cde.FieldType t)
    (copied : ∀ i : Fin vs.size, ∃ raw, Holds g.c w vs[i] raw ∧
      Encoded w' (off + i.val * 8) 8 raw) : Stored env g w' t x off := by
  apply h.storage
  intro i
  obtain ⟨v, read, enc⟩ := copied i
  refine ⟨v,read,?_⟩
  have size := h.length.trans (inline_count env a)
  cases a with
  | member | recordEnd => exact enc
  | value v =>
    have one : t.recordWords = 1 := by cases v <;> rfl
    have bound : i.val < 1 := Nat.lt_of_lt_of_eq i.isLt (size.trans one)
    rw [show i.val = 0 by omega, Nat.zero_mul, Nat.add_zero] at enc ⊢
    exact enc.narrow (Native.NativeType.bytes_le_word _)

theorem Flat.last {name : String} [a : Cde.FieldType t] (h : Flat env g s w t x vs) :
    Flat env g s w (.member name t .recordEnd) (x, ()) vs := by
  refine ⟨h.length.trans (inline_count env a), h.ready, ?_⟩
  intro w' off copied
  exact ⟨h.inline a copied, trivial⟩

theorem Flat.cons {name next : String} {head rest : Ty} {ys : Array Slot}
    {y : (Ty.member next head rest).denoteIn env} [a : Cde.FieldType t]
    (l : Flat env g s w t x vs) (r : Flat env g s w (.member next head rest) y ys) :
    Flat env g s w (.member name t (.member next head rest)) (x, y) (vs ++ ys) := by
  have size := l.length.trans (inline_count env a)
  refine ⟨by rw [Array.size_append, size, r.length]; rfl, ?_, ?_⟩
  · intro j
    have lt : j.val < vs.size + ys.size := Nat.lt_of_lt_of_eq j.isLt (Array.size_append ..)
    simp only [Fin.getElem_fin]
    by_cases small : j.val < vs.size
    · rw [Array.getElem_append_left small]
      exact l.ready ⟨_,small⟩
    · rw [Array.getElem_append_right (by omega)]
      exact r.ready ⟨j.val - vs.size,by omega⟩
  · intro w' off copied
    constructor
    · apply l.inline a
      intro i
      obtain ⟨v,read,enc⟩ := copied ⟨i.val,by rw [Array.size_append]; omega⟩
      exact ⟨v, by simpa only [Fin.getElem_fin, Array.getElem_append_left i.isLt] using read, enc⟩
    · apply r.storage
      intro i
      obtain ⟨v,read,enc⟩ := copied ⟨vs.size+i.val,by rw [Array.size_append]; omega⟩
      simp only [Fin.getElem_fin, Array.getElem_append_right (Nat.le_add_right ..),
        Nat.add_sub_cancel_left] at read
      refine ⟨v, read, ?_⟩
      change Encoded w' (off + (vs.size + i.val) * 8) 8 v at enc
      rw [size, Nat.add_mul, ← Nat.add_assoc] at enc
      exact enc

theorem flattenRows {rows : Nat}
    (xs : Vector (t.denoteIn env) rows) (vs : Vector (Array Slot) rows)
    (each : ∀ i : Fin rows, Flat env g s w t xs[i] vs[i]) :
    Flat env g s w (.array (.fixed rows) t) xs vs.toArray.flatten := by
  let width := cellCount env t
  let packed : Vector (Vector Slot width) rows := Vector.ofFn (fun i => ⟨vs[i],(each i).length⟩)
  have matrix : (packed.toArray.map Vector.toArray) = vs.toArray := by
    apply Array.ext (by simp)
    intro i hi _
    simp [packed,Vector.getElem_toArray]
  have flat : packed.flatten.toArray = vs.toArray.flatten := by
    change (packed.toArray.map Vector.toArray).flatten = _
    rw [matrix]
  have total : vs.toArray.flatten.size = rows*width := flat ▸ packed.flatten.size_toArray
  have low (i : Fin rows) (j : Fin vs[i].size) : j.val < width := Nat.lt_of_lt_of_eq j.isLt (each i).length
  have within (i : Fin rows) (j : Fin vs[i].size) : i.val*width+j.val < rows*width :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (low i j) _) (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ i.isLt)
  have access (i : Fin rows) (j : Fin vs[i].size) :
      vs.toArray.flatten[i.val*width+j.val]'(total.symm ▸ within i j) = vs[i][j] := by
    have nonzero : 0 < width := Nat.lt_of_le_of_lt (Nat.zero_le _) (low i j)
    have div : (i.val*width+j.val)/width = i.val := by
      rw [Nat.mul_comm i.val, Nat.mul_add_div nonzero, Nat.div_eq_of_lt (low i j), Nat.add_zero]
    have mod : (i.val*width+j.val)%width = j.val := by simp [Nat.mod_eq_of_lt (low i j)]
    apply Eq.trans (getElem_congr_coll flat.symm)
    change packed.flatten[i.val*width+j.val]'(within i j) = _
    rw [Vector.getElem_flatten]
    simp [div,mod,packed]
  refine ⟨total,?_,?_⟩
  · intro index
    have bound : index.val < rows*width := total ▸ index.isLt
    have nonzero := Nat.pos_of_lt_mul_left bound
    let i : Fin rows := ⟨index.val/width,(Nat.div_lt_iff_lt_mul nonzero).mpr bound⟩
    let j : Fin vs[i].size := ⟨index.val%width,by rw [(each i).length]; exact Nat.mod_lt _ nonzero⟩
    have atIndex : i.val*width + j.val = index.val := by simp [i,j,Nat.mul_comm,Nat.div_add_mod]
    have eq : vs.toArray.flatten[index] = vs[i][j] := by
      have got := access i j
      simpa only [Fin.getElem_fin,atIndex] using got
    rw [eq]
    exact (each i).ready j
  · intro w' start copied
    rw [Stored]
    intro i
    apply (each i).storage
    intro j
    have bound : i.val*width+j.val < vs.toArray.flatten.size := total.symm ▸ within i j
    obtain ⟨raw,read,cell⟩ := copied ⟨_,bound⟩
    exact ⟨raw,by simpa only [Fin.getElem_fin,access i j] using read,by
      simpa only [width,extent,leafType,Nat.add_mul,Nat.add_assoc,Nat.mul_assoc] using cell⟩


end Preservation
end LeanGen.AArch64
