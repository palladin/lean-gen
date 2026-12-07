import LeanGen.LLVM.Correctness

/-! Addresses of scoped source cells and their row-major locations in the IR heap. -/

set_option autoImplicit false
namespace LeanGen.LLVM.Preservation
open Cde (Region Ty Dim)

/-- Number of consecutive leaf cells occupied by one value, before conversion to bytes. -/
def cellCount (env : Dim.Env) : Ty → Nat
  | .array n t => n.eval env * cellCount env t
  | _ => 1

/-- The compiler's multiplication of nested dimensions yields the semantic row stride. -/
theorem fold_arrayDimensions (env : Dim.Env) (t : Ty) (start : Nat) :
    (arrayDimensions t).foldl (fun acc n => acc * n.eval env) start = start * cellCount env t := by
  induction t using cellCount.induct generalizing start with
  | case1 n t ih =>
    simpa only [arrayDimensions, cellCount, List.foldl_cons, Nat.mul_assoc] using ih (start * n.eval env)
  | case2 t notArray => cases t <;> first | exact (notArray _ _ rfl).elim | exact (Nat.mul_one start).symm

/-- A source lvalue can only denote a local, an enclosing local, or an element of an array lvalue. -/
inductive LocationPath (env : Dim.Env) : Region → Ty → Type where
  | here {r t} : LocationPath env (.local t r) t
  | outer {r t cell} : LocationPath env r t → LocationPath env (.local cell r) t
  | element {r n t} : LocationPath env r (.array n t) → Fin (n.eval env) → LocationPath env r t

/-- The typed getter and setter interpreted by the source evaluator. -/
def LocationPath.location {env : Dim.Env} {r : Region} {t : Ty} :
    LocationPath env r t → Cde.Location (r.denoteIn env) (t.denoteIn env)
  | .here => .fst
  | .outer loc => Semantics.Location.weaken loc.location
  | .element base i => Semantics.elementLocation base.location i

/-- Stack slots are numbered from the outside so entering a nested local preserves outer addresses. -/
def depth : Region → Nat
  | .root | .closed => 0
  | .local _ parent => depth parent + 1

/-- A position in a typed allocation, measured in leaf cells. -/
structure CellAddress where
  allocation : Nat
  index : Nat

/-- Resolve an lvalue using the frame's assignment of lexical slots to physical allocations. -/
def LocationPath.address {env : Dim.Env} (slots : Nat → Nat) {r : Region} {t : Ty} :
    LocationPath env r t → CellAddress
  | @LocationPath.here _ parent _ => ⟨slots (depth parent), 0⟩
  | .outer loc => loc.address slots
  | .element base i => let a := base.address slots; { a with index := a.index + i.val * cellCount env t }

/-- Weaken a path through arbitrarily many enclosing locals, as required by a borrow. -/
def LocationPath.lift {env : Dim.Env} {r outer : Region} {t : Ty} (p : LocationPath env r t) :
    Cde.Suffix r outer → LocationPath env outer t
  | .here => p
  | .under h => .outer (p.lift h)

theorem LocationPath.lift_location {env : Dim.Env} {r outer : Region} {t : Ty} (p : LocationPath env r t)
    (scope : Cde.Suffix r outer) :
    (p.lift scope).location = scope.location (types := .ofEnv env) p.location := by
  induction scope with
  | here => rfl
  | under parent ih => exact congrArg Semantics.Location.weaken ih

theorem LocationPath.lift_address {env : Dim.Env} {r outer : Region} {t : Ty} (p : LocationPath env r t)
    (scope : Cde.Suffix r outer) (slots : Nat → Nat) : (p.lift scope).address slots = p.address slots := by
  induction scope with
  | here => rfl
  | under parent ih => exact ih

/-- The native pointer for this cell on the chosen target. -/
def CellAddress.pointer (w : SizeWidth) (t : Ty) (a : CellAddress) : Eval.Value :=
  .ptr a.allocation (a.index * ((leafType t).width w / 8))

/-- The allocation covers the full object and its byte extent is a valid target offset. -/
structure Covers (env : Dim.Env) (w : SizeWidth) (m : Eval.Memory) (a : CellAddress) (t : Ty) : Prop where
  allocated : ∃ block, m[a.allocation]? = some block ∧ block.element = leafType t ∧
    a.index + cellCount env t ≤ block.cells.size ∧ block.element.allocationFits w block.cells.size = true

theorem Covers.element {env : Dim.Env} {w : SizeWidth} {m : Eval.Memory} {a : CellAddress}
    {n : Dim} {t : Ty} (covered : Covers env w m a (.array n t)) (i : Fin (n.eval env)) :
    Covers env w m { a with index := a.index + i.val * cellCount env t } t := by
  obtain ⟨block, found, element, capacity, fits⟩ := covered.allocated
  refine ⟨block, found, element, ?_, fits⟩
  change a.index + n.eval env * cellCount env t ≤ block.cells.size at capacity
  have range := Nat.mul_le_mul_right (cellCount env t) (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at range
  change a.index + i.val * cellCount env t + cellCount env t ≤ block.cells.size
  omega

/-- Decode one raw leaf. A pointer records its source lvalue and cannot designate an
unrelated allocation. Arrays are represented through their consecutive cells. -/
def LeafRep (env : Dim.Env) (w : SizeWidth) (slots : Nat → Nat) :
    (t : Ty) → t.denoteIn env → Eval.Value → Prop
  | .scalar k, x, raw => raw.decodeScalar k = some x
  | .bool, b, raw => raw = .word (if b then 1 else 0)
  | .index, i, raw => raw = .word i ∧ i < 2 ^ w.bits
  | .fin _, i, raw => raw = .word i.val ∧ i.val < 2 ^ w.bits
  | .ptr t _, loc, raw => ∃ path : LocationPath env _ t, loc = path.location ∧ raw = (path.address slots).pointer w t
  | .unit, _, raw => raw = .unit
  | .array .., _, _ => False

/-- A source vector corresponds element by element to the contiguous cells in one allocation. -/
def Stored (env : Dim.Env) (w : SizeWidth) (slots : Nat → Nat) (block : Eval.Allocation) :
    (t : Ty) → Nat → t.denoteIn env → Prop
  | .array n t, start, xs => ∀ i : Fin (n.eval env), Stored env w slots block t (start + i.val * cellCount env t) xs[i]
  | t, i, x => ∃ raw, block.cells[i]? = some (some raw) ∧ LeafRep env w slots t x raw

/-- Input marshaling establishes the full element-by-element invariant at the procedure boundary. -/
theorem stored_input (env : Dim.Env) (w : SizeWidth) (slots : Nat → Nat) (k : Cde.Scalar)
    (xs : Array k.denote) :
    Stored env w slots (.input (.scalar k) (xs.map (fun x => .word (k.toBits x))))
      (.array (.fixed xs.size) (.scalar k)) 0 xs.toVector := by
  intro i
  refine ⟨.word (k.toBits xs[i.val]), ?_, Eval.Value.decodeScalar_toBits ..⟩
  simp [Eval.Allocation.input, cellCount]

/-- A validated object and every position up to its end fit in the target pointer width. -/
theorem Covers.byte_bounds {env : Dim.Env} {w : SizeWidth} {m : Eval.Memory} {a : CellAddress} {t : Ty}
    (covered : Covers env w m a t) :
    0 < (leafType t).width w / 8 ∧ (a.index + cellCount env t) * ((leafType t).width w / 8) < 2 ^ w.bits := by
  obtain ⟨block, found, element, cap, fits⟩ := covered.allocated
  rw [element] at fits
  simp only [NativeType.allocationFits, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at fits
  have offset := Nat.mul_le_mul_right ((leafType t).width w / 8) cap
  exact ⟨Nat.pos_of_ne_zero fits.1, Nat.lt_of_le_of_lt offset
    (Nat.lt_of_lt_of_le fits.2 (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)))⟩

/-- The IR offset primitive used for a subscript computes the source element address, including
for nested arrays of arbitrary dimensions. The allocation bound discharges target-width wrapping. -/
theorem Covers.offset_element {env : Dim.Env} {w : SizeWidth} {m : Eval.Memory} {a : CellAddress}
    {n : Dim} {t : Ty} (covered : Covers env w m a (.array n t)) (i : Fin (n.eval env)) :
    (Eval.primitive w (.offset (leafType t)) [a.pointer w (.array n t), .word (i.val * cellCount env t)]).run m =
      .ok (({ a with index := a.index + i.val * cellCount env t } : CellAddress).pointer w t, m) := by
  let width := (leafType t).width w / 8
  let offset := i.val * cellCount env t
  have cap := (covered.element i).byte_bounds.2
  change (a.index + offset + cellCount env t) * width < 2 ^ w.bits at cap
  have smaller := Nat.mul_le_mul_right width (Nat.le_add_right (a.index + offset) (cellCount env t))
  have exactOffset := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt smaller cap)
  change Except.ok (Eval.Value.ptr a.allocation ((a.index * width + offset * width) % 2 ^ w.bits), m) =
    .ok (.ptr a.allocation ((a.index + offset) * width), m)
  rw [← Nat.add_mul, exactOffset]

/-- Whole-value local reads recover the value related to a source cell. -/
theorem read_stored {env : Dim.Env} {w : SizeWidth} {slots : Nat → Nat} {m : Eval.Memory}
    {a : CellAddress} {t : Ty} [hv : Cde.ByValue t] {x : t.denoteIn env}
    (covered : Covers env w m a t) {block : Eval.Allocation} (found : m[a.allocation]? = some block)
    (stored : Stored env w slots block t a.index x) :
    ∃ raw, (Eval.primitive w (.load (nativeType t)) [a.pointer w t]).run m = .ok (raw, m) ∧
      LeafRep env w slots t x raw := by
  have leaf : leafType t = nativeType t := by cases hv <;> rfl
  have count : cellCount env t = 1 := by cases hv <;> rfl
  have entry : ∃ raw, block.cells[a.index]? = some (some raw) ∧ LeafRep env w slots t x raw := by
    cases hv <;> exact stored
  obtain ⟨raw, cell, rep⟩ := entry
  obtain ⟨other, allocated, elem, size, _⟩ := covered.allocated
  rw [found] at allocated
  cases allocated
  rw [count] at size
  have bytes := covered.byte_bounds.1
  rw [leaf] at bytes elem
  refine ⟨raw, ?_, rep⟩
  unfold CellAddress.pointer
  rw [leaf]
  exact Eval.load_cell found ((NativeType.sameStorage_iff ..).2 (congrArg NativeType.ir elem.symm))
    bytes (by omega) (by simp [cell])

/-- The allocated span contains the source object at the indicated position. -/
def ObjectRep (env : Dim.Env) (w : SizeWidth) (slots : Nat → Nat) (m : Eval.Memory)
    (a : CellAddress) (t : Ty) (x : t.denoteIn env) : Prop :=
  Covers env w m a t ∧ ∃ block, m[a.allocation]? = some block ∧ Stored env w slots block t a.index x

/-- Each lexical local has its own source value and a corresponding object in the heap. -/
def StackRep (env : Dim.Env) (w : SizeWidth) (slots : Nat → Nat) (m : Eval.Memory) :
    (r : Region) → r.denoteIn env → Prop
  | .closed, _ | .root, _ => True
  | .local t parent, s => StackRep env w slots m parent s.2 ∧
      ObjectRep env w slots m ⟨slots (depth parent), 0⟩ t s.1

/-- Following any sequence of borrows and subscripts identifies the same object on both sides. -/
theorem LocationPath.object {env : Dim.Env} {w : SizeWidth} {slots : Nat → Nat} {m : Eval.Memory}
    {r : Region} {t : Ty} (path : LocationPath env r t) (s : r.denoteIn env)
    (represented : StackRep env w slots m r s) :
    ObjectRep env w slots m (path.address slots) t (path.location.get s) := by
  induction path with
  | here => exact represented.2
  | outer p ih => exact ih s.2 represented.1
  | element base i ih =>
    obtain ⟨covered, block, found, stored⟩ := ih s represented
    exact ⟨covered.element i, block, found, stored i⟩

/-- A whole-value read through a scoped address observes its source getter in the IR heap. -/
theorem LocationPath.read {env : Dim.Env} {w : SizeWidth} {slots : Nat → Nat} {m : Eval.Memory}
    {r : Region} {t : Ty} [Cde.ByValue t] (path : LocationPath env r t) (s : r.denoteIn env)
    (represented : StackRep env w slots m r s) :
    ∃ raw, (Eval.primitive w (.load (nativeType t)) [(path.address slots).pointer w t]).run m = .ok (raw, m) ∧
      LeafRep env w slots t (path.location.get s) raw := by
  obtain ⟨covered, block, found, stored⟩ := path.object s represented
  exact read_stored covered found stored

/-- A store preserves all allocation shapes and the values outside its destination span. -/
structure HeapUpdate (m m' : Eval.Memory) (a : CellAddress) (size : Nat) : Prop where
  frame : ∀ id block, m[id]? = some block → ∃ next, m'[id]? = some next ∧
    next.element = block.element ∧ next.cells.size = block.cells.size ∧ next.writable = block.writable ∧
    ∀ j, (id ≠ a.allocation ∨ j < a.index ∨ a.index + size ≤ j) → next.cells[j]? = block.cells[j]?

private theorem chunk_bounds {n start i size : Nat} (hi : i < n) :
    start ≤ start + i * size ∧ start + i * size + size ≤ start + n * size := by
  have bound := Nat.mul_le_mul_right size (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at bound
  omega

private theorem Stored.congr_cells {env : Dim.Env} {w : SizeWidth} {slots : Nat → Nat} {b b' : Eval.Allocation}
    {t : Ty} {start : Nat} {x : t.denoteIn env} (stored : Stored env w slots b t start x)
    (same : ∀ j, start ≤ j → j < start + cellCount env t → b'.cells[j]? = b.cells[j]?) :
    Stored env w slots b' t start x := by
  induction t using cellCount.induct generalizing start with
  | case1 n t ih =>
    intro i
    apply ih (stored i)
    intro j lo hi
    have bound := chunk_bounds (start := start) (size := cellCount env t) i.isLt
    exact same j (Nat.le_trans bound.1 lo) (Nat.lt_of_lt_of_le hi bound.2)
  | case2 t h =>
    cases t <;> first | exact (h _ _ rfl).elim | (
      obtain ⟨v, atCell, rep⟩ := stored
      exact ⟨v, (same start (Nat.le_refl _) (by exact Nat.lt_succ_self _)).trans atCell, rep⟩)

theorem HeapUpdate.covers {env : Dim.Env} {w : SizeWidth} {m m' : Eval.Memory} {changed a : CellAddress}
    {t : Ty} {range : Nat} (u : HeapUpdate m m' changed range) (cover : Covers env w m a t) : Covers env w m' a t := by
  obtain ⟨b, found, leaf, cap, fits⟩ := cover.allocated
  obtain ⟨b', found', elem, size, _, _⟩ := u.frame _ _ found
  exact ⟨b', found', elem.trans leaf, size.symm ▸ cap, by rwa [elem, size]⟩

private theorem HeapUpdate.preserve {env : Dim.Env} {w : SizeWidth} {m m' : Eval.Memory} {changed a : CellAddress}
    {t : Ty} {range : Nat} {slots : Nat → Nat} {x : t.denoteIn env}
    (u : HeapUpdate m m' changed range) (rep : ObjectRep env w slots m a t x)
    (disjoint : a.allocation ≠ changed.allocation ∨ a.index + cellCount env t ≤ changed.index ∨
      changed.index + range ≤ a.index) : ObjectRep env w slots m' a t x := by
  obtain ⟨covered, b, found, stored⟩ := rep
  obtain ⟨b', found', _, _, _, unchanged⟩ := u.frame _ _ found
  refine ⟨u.covers covered, b', found', stored.congr_cells ?_⟩
  intro j lo hi
  apply unchanged j
  rcases disjoint with ids | left | right
  · exact Or.inl ids
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (by omega))

theorem HeapUpdate.widen {m m' : Eval.Memory} {a b : CellAddress} {n k : Nat}
    (u : HeapUpdate m m' a n) (id : a.allocation = b.allocation)
    (lo : b.index ≤ a.index) (hi : a.index + n ≤ b.index + k) : HeapUpdate m m' b k := by
  constructor
  intro i old found
  obtain ⟨next, f, e, s, w, cells⟩ := u.frame _ _ found
  refine ⟨next, f, e, s, w, fun j outside => cells j ?_⟩
  rcases outside with neq | low | high
  · exact Or.inl (id ▸ neq)
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (by omega))

theorem ObjectRep.element {env : Dim.Env} {w : SizeWidth} {slots : Nat → Nat} {m : Eval.Memory}
    {a : CellAddress} {n : Dim} {t : Ty} {xs : Vector (t.denoteIn env) (n.eval env)}
    (rep : ObjectRep env w slots m a (.array n t) xs) (i : Fin (n.eval env)) :
    ObjectRep env w slots m { a with index := a.index + i.val * cellCount env t } t xs[i] := by
  obtain ⟨cover, b, found, stored⟩ := rep
  exact ⟨cover.element i, b, found, stored i⟩

private theorem ObjectRep.set_element {env : Dim.Env} {w : SizeWidth} {m m' : Eval.Memory} {a : CellAddress}
    {n : Dim} {t : Ty} {slots : Nat → Nat} {xs : Vector (t.denoteIn env) (n.eval env)}
    {x : t.denoteIn env} (old : ObjectRep env w slots m a (.array n t) xs) (i : Fin (n.eval env))
    (update : HeapUpdate m m' { a with index := a.index + i.val * cellCount env t } (cellCount env t))
    (write : ObjectRep env w slots m' { a with index := a.index + i.val * cellCount env t } t x) :
    ObjectRep env w slots m' a (.array n t) (xs.set i x) := by
  obtain ⟨_, b, found, value⟩ := write
  refine ⟨update.covers old.1, b, found, ?_⟩
  intro j
  by_cases eq : i = j
  · subst j
    change Stored env w slots b t _ (xs.set i x)[i.val]
    rw [Vector.getElem_set_self i.isLt]
    exact value
  · have ne : i.val ≠ j.val := fun h => eq (Fin.ext h)
    obtain ⟨_, b', found', kept⟩ := update.preserve (old.element j) (by
      right
      change a.index + ↑j * cellCount env t + cellCount env t ≤ a.index + ↑i * cellCount env t ∨
        a.index + ↑i * cellCount env t + cellCount env t ≤ a.index + ↑j * cellCount env t
      by_cases ji : j.val < i.val
      · exact Or.inl (chunk_bounds ji).2
      · exact Or.inr (chunk_bounds (by omega : i.val < j.val)).2)
    rw [found] at found'
    cases found'
    simpa [Vector.getElem_set_ne i.isLt j.isLt ne] using kept

/-- Simultaneously live lexical slots denote distinct IR allocations. -/
def DistinctSlots (slots : Nat → Nat) (r : Region) : Prop :=
  ∀ i j, i < depth r → j < depth r → slots i = slots j → i = j

theorem LocationPath.slot {env : Dim.Env} {r : Region} {t : Ty} (p : LocationPath env r t)
    (slots : Nat → Nat) : ∃ j, j < depth r ∧ (p.address slots).allocation = slots j := by
  induction p with
  | here => exact ⟨_, Nat.lt_succ_self _, rfl⟩
  | outer p ih => obtain ⟨j, h, found⟩ := ih; exact ⟨j, Nat.lt_succ_of_lt h, found⟩
  | element p i ih => exact ih

theorem StackRep.frame {env : Dim.Env} {w : SizeWidth} {m m' : Eval.Memory} {changed : CellAddress}
    {size : Nat} {slots : Nat → Nat} {r : Region} {s : r.denoteIn env}
    (old : StackRep env w slots m r s) (update : HeapUpdate m m' changed size)
    (other : ∀ i, i < depth r → slots i ≠ changed.allocation) : StackRep env w slots m' r s := by
  induction r using depth.induct with
  | case1 | case2 => trivial
  | case3 t parent ih =>
    exact ⟨ih old.1 (fun i h => other i (Nat.lt_succ_of_lt h)),
      update.preserve old.2 (Or.inl (other (depth parent) (Nat.lt_succ_self _)))⟩

private theorem LocationPath.replace {env : Dim.Env} {w : SizeWidth} {slots : Nat → Nat} {r : Region} {t : Ty}
    (path : LocationPath env r t) {s : r.denoteIn env} {x : t.denoteIn env} {m m' : Eval.Memory}
    (distinct : DistinctSlots slots r) (old : StackRep env w slots m r s)
    (update : HeapUpdate m m' (path.address slots) (cellCount env t))
    (written : ObjectRep env w slots m' (path.address slots) t x) :
    StackRep env w slots m' r (path.location.set x s) := by
  induction path with
  | @here parent t =>
    refine ⟨StackRep.frame old.1 update ?_, written⟩
    intro i hi same
    have eq := distinct i (depth parent) (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self _) same
    omega
  | @outer parent t cell p ih =>
    have distinct' : DistinctSlots slots parent := fun i j lo hi =>
      distinct i j (Nat.lt_succ_of_lt lo) (Nat.lt_succ_of_lt hi)
    obtain ⟨j, hj, slot⟩ := p.slot slots
    refine ⟨ih distinct' old.1 update written, update.preserve old.2 (Or.inl ?_)⟩
    change slots (depth parent) ≠ (p.address slots).allocation
    rw [slot]
    intro same
    have eq := distinct (depth parent) j (Nat.lt_succ_self _) (Nat.lt_succ_of_lt hj) same
    omega
  | @element r n t base i ih =>
    have range := chunk_bounds (start := (base.address slots).index) (size := cellCount env t) i.isLt
    exact ih distinct old (update.widen rfl range.1 range.2) ((base.object s old).set_element i update written)

theorem update_one_cell {m : Eval.Memory} {a : CellAddress} {b : Eval.Allocation}
    (allocated : m[a.allocation]? = some b) (v : Eval.Value) :
    HeapUpdate m (m.set! a.allocation { b with cells := b.cells.set! a.index (some v) }) a 1 := by
  have valid := (Array.getElem?_eq_some_iff.mp allocated).1
  constructor
  intro id block found
  by_cases same : id = a.allocation
  · subst id
    rw [allocated] at found
    cases found
    refine ⟨{ b with cells := b.cells.set! a.index (some v) }, ?_, rfl, ?_, rfl, ?_⟩
    · simp [Array.set!, valid]
    · simp [Array.set!]
    · intro j outside
      have ne : a.index ≠ j := by rcases outside with neq | less | more <;> first | contradiction | omega
      simp [Array.set!, ne]
  · refine ⟨block, ?_, rfl, rfl, rfl, fun _ _ => rfl⟩
    simpa [Array.set!, Array.getElem?_setIfInBounds, Ne.symm same] using found

/-- Writing through any live source lvalue changes exactly its denoted cell. Reads through
aliases subsequently observe the new value and every other live object retains its value. -/
theorem LocationPath.write {env : Dim.Env} {w : SizeWidth} {slots : Nat → Nat} {m : Eval.Memory}
    {r : Region} {t : Ty} [hv : Cde.ByValue t] (path : LocationPath env r t) {s : r.denoteIn env}
    {x : t.denoteIn env} {v : Eval.Value} (distinct : DistinctSlots slots r) (stack : StackRep env w slots m r s)
    (writable : ∀ block, m[(path.address slots).allocation]? = some block → block.writable = true)
    (value : LeafRep env w slots t x v) :
    ∃ m', (Eval.primitive w (.store (nativeType t)) [(path.address slots).pointer w t, v]).run m = .ok (.unit, m') ∧
      HeapUpdate m m' (path.address slots) (cellCount env t) ∧ StackRep env w slots m' r (path.location.set x s) := by
  let a := path.address slots
  obtain ⟨covers, b, found, _⟩ := path.object s stack
  obtain ⟨other, allocated, elem, size, _⟩ := covers.allocated
  rw [found] at allocated
  cases allocated
  have leaf : leafType t = nativeType t := by cases hv <;> rfl
  have count : cellCount env t = 1 := by cases hv <;> rfl
  have inBounds : a.index < b.cells.size := by rw [count] at size; exact size
  let b' := { b with cells := b.cells.set! a.index (some v) }
  let out := m.set! a.allocation b'
  have changeHeap : HeapUpdate m out a (cellCount env t) := count ▸ update_one_cell found v
  refine ⟨out, ?_, changeHeap, path.replace distinct stack changeHeap ⟨changeHeap.covers covers, b', ?_, ?_⟩⟩
  · unfold CellAddress.pointer
    rw [leaf]
    exact Eval.store_cell found ((NativeType.sameStorage_iff ..).2 (congrArg NativeType.ir (elem.trans leaf).symm))
      (leaf ▸ covers.byte_bounds.1) inBounds (writable _ found) v
  · have h : a.allocation < m.size := (Array.getElem?_eq_some_iff.mp found).1
    change (m.set! a.allocation b')[a.allocation]? = some b'
    simp [Array.set!, h]
  · have cell : b'.cells[a.index]? = some (some v) := by simp [b', Array.set!, inBounds]
    cases hv <;> exact ⟨v, cell, value⟩

/-- The active local types obey the same lifetime condition required by each Cde binder. -/
def LiveStack : Region → Prop
  | .root | .closed => True
  | .local t r => LiveStack r ∧ Cde.Live r t

private theorem suffix_depth {r outer : Region} (p : Cde.Suffix r outer) : depth r ≤ depth outer := by
  induction p with
  | here => exact Nat.le_refl _
  | under p ih => exact Nat.le_succ_of_le ih

theorem LocationPath.address_congr {env : Dim.Env} {r : Region} {t : Ty} (p : LocationPath env r t)
    {f g : Nat → Nat} (same : ∀ i, i < depth r → f i = g i) : p.address f = p.address g := by
  induction p with
  | @here parent _ => simp [address, same (depth parent) (Nat.lt_succ_self _)]
  | outer p ih => exact ih fun i h => same i (Nat.lt_succ_of_lt h)
  | element p i ih => simp only [address, ih same]

theorem LeafRep.congr_slots {env : Dim.Env} {w : SizeWidth} {r : Region} {t : Ty}
    {f g : Nat → Nat} {x : t.denoteIn env} {raw : Eval.Value} (live : Cde.Live r t)
    (old : LeafRep env w f t x raw) (same : ∀ i, i < depth r → f i = g i) : LeafRep env w g t x raw := by
  cases live with
  | ptr path _ =>
    obtain ⟨p, loc, value⟩ := old
    exact ⟨p, loc, by rwa [← p.address_congr (f := f) (g := g) (fun i h => same i (Nat.lt_of_lt_of_le h (suffix_depth path)))]⟩
  | scalar | index | fin | bool | unit | array => exact old

theorem Stored.congr_slots {env : Dim.Env} {w : SizeWidth} {r : Region} {t : Ty}
    {f g : Nat → Nat} {x : t.denoteIn env} {b : Eval.Allocation} {i : Nat} (live : Cde.Live r t)
    (old : Stored env w f b t i x) (same : ∀ j, j < depth r → f j = g j) : Stored env w g b t i x := by
  induction live generalizing i with
  | array lt ih => exact fun idx => ih (old idx)
  | scalar | index | fin | bool | unit | ptr =>
    obtain ⟨v, atCell, raw⟩ := old
    exact ⟨v, atCell, raw.congr_slots (by constructor <;> assumption) same⟩

theorem StackRep.congr_slots {env : Dim.Env} {w : SizeWidth} {r : Region} {f g : Nat → Nat}
    {s : r.denoteIn env} {m : Eval.Memory} (live : LiveStack r) (stack : StackRep env w f m r s)
    (same : ∀ i, i < depth r → f i = g i) : StackRep env w g m r s := by
  induction r using depth.induct with
  | case1 | case2 => trivial
  | case3 t parent ih =>
    have outer := fun i (h : i < depth parent) => same i (Nat.lt_succ_of_lt h)
    obtain ⟨covered, b, found, stored⟩ := stack.2
    refine ⟨ih live.1 stack.1 outer, ?_⟩
    change ObjectRep env w g m ⟨g (depth parent), 0⟩ t s.1
    rw [← same _ (Nat.lt_succ_self _)]
    exact ⟨covered, b, found, stored.congr_slots live.2 outer⟩

/-- Associate the new lexical level with an already reserved IR allocation. -/
def enterSlot (slots : Nat → Nat) (r : Region) (allocation : Nat) (i : Nat) : Nat :=
  if i = depth r then allocation else slots i

theorem enterSlot_outer {slots : Nat → Nat} {r : Region} {allocation i : Nat} (lo : i < depth r) :
    enterSlot slots r allocation i = slots i := by simp [enterSlot, Nat.ne_of_lt lo]

theorem enterSlot_distinct {slots : Nat → Nat} {r : Region} {t : Ty} {id : Nat}
    (prior : DistinctSlots slots r) (fresh : ∀ i, i < depth r → slots i ≠ id) :
    DistinctSlots (enterSlot slots r id) (.local t r) := by
  intro i j hi hj identical
  change i < depth r + 1 at hi
  change j < depth r + 1 at hj
  by_cases a : i = depth r <;> by_cases b : j = depth r
  · exact a.trans b.symm
  · exact (fresh j (by omega) (by simpa [enterSlot, a, b] using identical.symm)).elim
  · exact (fresh i (by omega) (by simpa [enterSlot, a, b] using identical)).elim
  · exact prior i j (by omega) (by omega) (by simpa [enterSlot, a, b] using identical)

/-- Initialize a reserved scalar or pointer local. The exposed pointer represents the source
binder, and the complete extended source stack is represented after the actual IR store. -/
theorem enter_local {env : Dim.Env} {w : SizeWidth} {slots : Nat → Nat} {m : Eval.Memory}
    {r : Region} {t : Ty} [hv : Cde.ByValue t] [lt : Cde.Live r t] {s : r.denoteIn env} {x : t.denoteIn env}
    {raw : Eval.Value} (id : Nat) {b : Eval.Allocation} (allocated : m[id]? = some b)
    (typed : b.element = nativeType t) (room : 0 < b.cells.size) (fits : b.element.allocationFits w b.cells.size = true)
    (writable : b.writable = true) (distinct : DistinctSlots slots r) (fresh : ∀ j, j < depth r → slots j ≠ id)
    (live : LiveStack r) (old : StackRep env w slots m r s) (value : LeafRep env w slots t x raw) :
    let next := enterSlot slots r id
    ∃ m', (Eval.primitive w (.store (nativeType t)) [.ptr id 0, raw]).run m = .ok (.unit, m') ∧
      HeapUpdate m m' ⟨id, 0⟩ 1 ∧ StackRep env w next m' (.local t r) (x, s) ∧ DistinctSlots next (.local t r) ∧
      LeafRep env w next (.ptr t (.local t r)) Cde.Location.fst (.ptr id 0) := by
  dsimp only
  let a : CellAddress := ⟨id, 0⟩
  let b' := { b with cells := b.cells.set! 0 (some raw) }
  let out := m.set! id b'
  have leaf : leafType t = nativeType t := by cases hv <;> rfl
  have count : cellCount env t = 1 := by cases hv <;> rfl
  have covered : Covers env w m a t := ⟨b, allocated, typed.trans leaf.symm, by simp [a, count]; omega, fits⟩
  have write := Eval.store_cell (w := w) allocated ((NativeType.sameStorage_iff ..).2 (congrArg NativeType.ir typed.symm))
    (leaf ▸ covered.byte_bounds.1) room writable raw
  have updated : HeapUpdate m out a 1 := update_one_cell (a := a) (b := b) allocated raw
  have nextStack : StackRep env w (enterSlot slots r id) out r s := (old.frame updated fresh).congr_slots live (fun i lo => (enterSlot_outer lo).symm)
  refine ⟨out, by simpa [out, b'] using write, updated, ⟨nextStack, ?_⟩, enterSlot_distinct distinct fresh, ?_⟩
  · change ObjectRep env w (enterSlot slots r id) out ⟨enterSlot slots r id (depth r), 0⟩ t x
    rw [show enterSlot slots r id (depth r) = id by simp [enterSlot]]
    have ok := (Array.getElem?_eq_some_iff.mp allocated).1
    refine ⟨updated.covers covered, b', by change (m.set! id b')[id]? = some b'; simp [Array.set!, ok], ?_⟩
    have cell : b'.cells[0]? = some (some raw) := by simp [b', Array.set!, room]
    have rep : LeafRep env w (enterSlot slots r id) t x raw := value.congr_slots lt (fun i h => (enterSlot_outer h).symm)
    cases hv <;> exact ⟨raw, cell, rep⟩
  · refine ⟨.here, rfl, ?_⟩
    simp [LocationPath.address, CellAddress.pointer, enterSlot]

/-- Discharging a local restores the original mapping for every surviving source cell. -/
theorem leave_local {env : Dim.Env} {w : SizeWidth} {slots : Nat → Nat} {m : Eval.Memory} {r : Region}
    {t : Ty} {id : Nat} {x : t.denoteIn env} {s : r.denoteIn env} (live : LiveStack r)
    (stack : StackRep env w (enterSlot slots r id) m (.local t r) (x, s)) : StackRep env w slots m r s :=
  stack.1.congr_slots live fun _ h => enterSlot_outer h

/-- A store to a local leaves every other allocation, including its access mode, unchanged. -/
theorem HeapUpdate.elsewhere {m m' : Eval.Memory} {a : CellAddress} {n id : Nat} {b : Eval.Allocation}
    (update : HeapUpdate m m' a n) (other : id ≠ a.allocation) (found : m[id]? = some b) : m'[id]? = some b := by
  obtain ⟨after, atId, element, _, writable, cells⟩ := update.frame id b found
  have same := Array.ext_getElem? fun j => cells j (Or.inl other)
  cases after; cases b; cases same; cases element; cases writable
  exact atId

/-- The caller's allocations remain an exact prefix of the machine heap throughout a kernel. -/
structure CallerPrefix (caller mem : Eval.Memory) : Prop where
  fits : caller.size ≤ mem.size
  stored : ∀ i (hi : i < caller.size), mem[i]? = some caller[i]

theorem CallerPrefix.append (caller extra : Eval.Memory) : CallerPrefix caller (caller ++ extra) where
  fits := by simp
  stored i hi := by simp [Array.getElem?_append_left hi, Array.getElem?_eq_getElem hi]

/-- Restore the observable caller memory when the IR machine returns from the frame. -/
theorem CallerPrefix.shrink {caller mem : Eval.Memory} (h : CallerPrefix caller mem) : mem.shrink caller.size = caller := by
  apply Array.ext
  · simp [Nat.min_eq_left h.fits]
  · intro i hm hc
    rw [Array.getElem_shrink]
    exact (Array.getElem?_eq_some_iff.mp (h.stored i hc)).2

theorem HeapUpdate.caller {caller m m' : Eval.Memory} {a : CellAddress} {n : Nat}
    (update : HeapUpdate m m' a n) (before : CallerPrefix caller m) (localId : caller.size ≤ a.allocation) :
    CallerPrefix caller m' := by
  have present (i : Nat) (hi : i < caller.size) : m'[i]? = some caller[i] :=
    update.elsewhere (by omega) (before.stored i hi)
  refine ⟨?_, present⟩
  by_cases empty : caller.size = 0
  · omega
  · have last := (Array.getElem?_eq_some_iff.mp (present (caller.size - 1) (by omega))).1
    omega

end LeanGen.LLVM.Preservation
