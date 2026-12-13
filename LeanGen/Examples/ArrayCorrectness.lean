import LeanGen.Examples.Array
import LeanGen.Semantics

/-! A sequence result consists of its cell count and the written prefix.
The unused suffix of the caller's output buffer is preserved. -/

set_option autoImplicit false

namespace LeanGen.Examples.Output

open Semantics

abbrev region (k : Cde.Scalar) (cap : Nat) :=
  Cde.Region.local (.array (.fixed cap) (.scalar k)) .empty

abbrev buffer (k : Cde.Scalar) (cap : Nat) :
    backend.Local (region k cap) (.array (.fixed cap) (.scalar k)) :=
  .here (fun _ => .ok Cde.Location.fst)

variable {k : Cde.Scalar} {cap : Nat}

/-- Every initial buffer yields the given output and keeps the remaining cells. -/
def Writes (program : backend.Stm (region k cap) .u64) (ys : List k.denote) : Prop :=
  ∀ init : Vector k.denote cap, ∃ dst : Vector k.denote cap,
    program (init, ()) = .ok (ys.length.toUInt64, dst, ()) ∧
    dst.toList = ys ++ init.toList.drop ys.length

/-- Read exactly the number of cells reported by the procedure. -/
def result (program : backend.Stm (region k cap) .u64) (init : Vector k.denote cap) :
    Except Fault (List k.denote) := do
  let (count, dst, _) ← program (init, ())
  return dst.toList.take count.toNat

/-- On a buffer whose capacity fits the native length word the count cannot wrap. -/
theorem Writes.result_eq {program : backend.Stm (region k cap) .u64} {ys : List k.denote}
    (h : Writes program ys) (bound : cap < UInt64.size) (init : Vector k.denote cap) :
    result program init = .ok ys := by
  obtain ⟨dst, run, contents⟩ := h init
  have fits : ys.length < UInt64.size := by
    have size := congrArg List.length contents
    simp only [Vector.length_toList, List.length_append, List.length_drop] at size
    omega
  simp only [result, run, bind_ok, pure_eq_ok, contents,
    UInt64.toNat_ofNat_of_lt' fits, List.take_left]

theorem append_cell {α : Type} {init dst : Vector α cap} {pre : List α}
    (h : dst.toList = pre ++ init.toList.drop pre.length) (x : α) (lt : pre.length < cap) :
    (dst.set pre.length x lt).toList =
      (pre ++ [x]) ++ init.toList.drop (pre ++ [x]).length := by
  rw [Vector.toList_set, h, List.set_append_right _ _ (Nat.le_refl _),
    List.drop_eq_getElem_cons (l := init.toList) (by simpa using lt)]
  simp

/-- A loop that writes cell i on step i preserves the unused suffix. -/
theorem loop_writes (ys : List k.denote) (fits : ys.length ≤ cap)
    (body : Nat → Stm (Vector k.denote cap × Unit) .unit)
    (step : ∀ i (hi : i < ys.length) (dst : Vector k.denote cap),
      body i (dst, ()) = .ok ((), dst.set i ys[i] (Nat.lt_of_lt_of_le hi fits), ()))
    (init : Vector k.denote cap) :
    ∃ last : Vector k.denote cap, loop body 0 ys.length (init, ()) = .ok ((), last, ()) ∧
      last.toList = ys ++ init.toList.drop ys.length := by
  have go (remaining i : Nat) (count : i + remaining = ys.length)
      (dst : Vector k.denote cap) (written : dst.toList = ys.take i ++ init.toList.drop i) :
      ∃ last : Vector k.denote cap, loop body i remaining (dst, ()) = .ok ((), last, ()) ∧
        last.toList = ys ++ init.toList.drop ys.length := by
    induction remaining generalizing i dst with
    | zero =>
      simp only [Nat.add_zero] at count
      exact ⟨dst, rfl, by simpa [count] using written⟩
    | succ remaining ih =>
      have hi : i < ys.length := by omega
      simp only [loop, step i hi, bind_ok]
      apply ih (i+1) (by omega)
      have ht : (ys.take i).length = i := by simp [Nat.le_of_lt hi]
      have hp := append_cell (pre := ys.take i) (init := init) (dst := dst)
        (by rwa [ht]) ys[i] (by omega)
      simpa only [ht, List.length_append, List.length_singleton,
        List.take_succ_eq_append_getElem hi] using hp
  exact go ys.length 0 (by simp) init (by simp)

/-- Prove a counted output loop one cell at a time. -/
theorem writeArray_correct (ys : List k.denote) (fits : ys.length ≤ cap)
    (len : backend.Exp (region k cap) .index)
    (value : backend.Exp (region k cap) .index → backend.Exp (region k cap) (.scalar k))
    (size : ∀ s, len s = .ok ys.length)
    (cell : ∀ i (hi : i < ys.length) s, value (fun _ => .ok i) s = .ok ys[i]) :
    Writes (writeArray backend (buffer k cap) len value) ys := by
  intro init
  let body := fun i : Nat => backend.arraySet (buffer k cap)
    (backend.checkFin (.fixed cap) (fun _ => .ok i)) (value (fun _ => .ok i))
  have step (i : Nat) (hi : i < ys.length) (dst : Vector k.denote cap) :
      body i (dst, ()) = .ok ((), dst.set i ys[i] (Nat.lt_of_lt_of_le hi fits), ()) := by
    have b := Nat.lt_of_lt_of_le hi fits
    change (do
      let p ← (do
        let j ← (if h : i < cap then Except.ok (ε := Fault) (⟨i, h⟩ : Fin cap)
                  else .error .outOfBounds)
        return elementLocation (Cde.Location.fst (σ := Unit) (α := Vector k.denote cap)) j)
      let x ← value (fun _ => .ok i) (dst, ())
      return ((), p.set x (dst, ()))) = _
    rw [dite_eq_left b]
    simp only [bind_ok, cell i hi]
    rfl
  obtain ⟨dst, h, eq⟩ := loop_writes ys fits body step init
  refine ⟨dst, ?_, eq⟩
  change (do
    let n ← len (init, ())
    let (_, state) ← loop body 0 (n - 0) (init, ())
    return (n.toUInt64, state)) = _
  rw [size, bind_ok, Nat.sub_zero, h]
  rfl

abbrev cursor (k : Cde.Scalar) (cap : Nat) := Cde.Region.local .index (region k cap)

abbrev pos (k : Cde.Scalar) (cap : Nat) : backend.Local (cursor k cap) .index :=
  localOf Cde.Location.fst

abbrev dest (k : Cde.Scalar) (cap : Nat) :
    backend.Local (cursor k cap) (.array (.fixed cap) (.scalar k)) :=
  backend.weakenLocal (buffer k cap)

theorem withOutput_correct (ys : List k.denote)
    (body : backend.Local (cursor k cap) (.array (.fixed cap) (.scalar k)) →
      backend.Local (cursor k cap) .index → backend.Stm (cursor k cap) .unit)
    (run : ∀ init : Vector k.denote cap, ∃ dst : Vector k.denote cap,
      body (dest k cap) (pos k cap) (0, init, ()) = .ok ((), ys.length, dst, ()) ∧
        dst.toList = ys ++ init.toList.drop ys.length) :
    Writes (withOutput backend (buffer k cap) body) ys := by
  intro init
  obtain ⟨dst, h, eq⟩ := run init
  refine ⟨dst, ?_, eq⟩
  change (do
    let r ← (do
      let (_, s) ← body (dest k cap) (pos k cap) (0, init, ())
      return (s.1.toUInt64, s))
    return (r.1, r.2.2)) = _
  rw [h]
  rfl

variable {Γ : Cde.Region} {t : Cde.Ty}

/-- Canonical state after writing a prefix that fits. -/
def filled {α : Type} (init : Vector α cap) (pre : List α) : Vector α cap :=
  ⟨(pre.take cap ++ init.toList.drop pre.length).toArray, by simp; omega⟩

@[simp] theorem filled_nil {α : Type} (init : Vector α cap) : filled init [] = init := by
  simp [filled]; rfl

theorem filled_list {α : Type} (init : Vector α cap) (pre : List α) (fits : pre.length ≤ cap) :
    (filled init pre).toList = pre ++ init.toList.drop pre.length := by
  simp [filled, List.take_of_length_le fits]

theorem filled_snoc {α : Type} (init : Vector α cap) (pre : List α) (x : α) (lt : pre.length < cap) :
    filled init (pre ++ [x]) = (filled init pre).set pre.length x lt := by
  apply Vector.toList_inj.mp
  rw [filled_list _ _ (by simp; omega)]
  exact (append_cell (filled_list init pre (Nat.le_of_lt lt)) x lt).symm

abbrev written {α : Type} (init : Vector α cap) (pre : List α) :=
  (pre.length, filled init pre, ())

theorem withLocal_apply [Cde.ByValue t] [Cde.Live Γ t]
    (x : backend.Exp Γ t) (f : backend.Local (.local t Γ) t → backend.Stm (.local t Γ) .unit)
    (s : Γ.denote) :
    backend.withLocal x f s = (do
      let v ← x s
      let (_, _, u) ← f (localOf Cde.Location.fst) (v, s)
      return ((), u)) := rfl

theorem if_apply (p : backend.Exp Γ .bool) (a b : backend.Stm Γ .unit) (s : Γ.denote) :
    backend.if_ p a b s = (do if ← p s then a s else b s) := rfl

theorem withOutput_written (ys : List k.denote) (fits : ys.length ≤ cap)
    (body : backend.Local (cursor k cap) (.array (.fixed cap) (.scalar k)) →
      backend.Local (cursor k cap) .index → backend.Stm (cursor k cap) .unit)
    (run : ∀ init : Vector k.denote cap,
      body (dest k cap) (pos k cap) (0, init, ()) = .ok ((), written init ys)) :
    Writes (withOutput backend (buffer k cap) body) ys := by
  apply withOutput_correct
  exact fun init => ⟨_, run init, filled_list init ys fits⟩

/-- The store and increment work under any number of extra locals. -/
theorem emitCell_correct (out : backend.Local Γ (.array (.fixed cap) (.scalar k)))
    (p : backend.Local Γ .index) (value : backend.Exp Γ (.scalar k))
    (s mid final : Γ.denote) {i : Nat} (hi : i < cap)
    (read : backend.dref p s = .ok i)
    (store : backend.arraySet out (fun _ => .ok ⟨i,hi⟩) value s = .ok ((), mid))
    (same : backend.dref p mid = .ok i)
    (inc : backend.assign p (fun _ => .ok (i+1)) mid = .ok ((), final)) :
    emitCell backend out p value s = .ok ((), final) := by
  have check : backend.checkFin (.fixed cap) (backend.dref p) s = .ok ⟨i,hi⟩ := by
    change (do
      let j ← backend.dref p s
      if h : j < cap then return (⟨j,h⟩ : Fin cap) else throw Fault.outOfBounds) = _
    simp [read, hi]
  have next : backend.indexNext (backend.dref p) (backend.dim (.fixed cap)) mid = .ok (i+1) := by
    rw [indexNext_apply, same]
    exact congrArg Except.ok (Nat.min_eq_left hi)
  have st : backend.arraySet out (backend.checkFin (.fixed cap) (backend.dref p)) value s =
      .ok ((), mid) := by
    change (do
      let q ← (do
        let ptr ← out.pointer s
        let j ← backend.checkFin (.fixed cap) (backend.dref p) s
        return elementLocation ptr j)
      let x ← value s
      return ((), (out.path.location (types := .ofEnv (fun _ => 0)) q).set x s)) = _
    rw [check]
    exact store
  change (do
    let (_, u) ← backend.arraySet out (backend.checkFin (.fixed cap) (backend.dref p)) value s
    backend.assign p (backend.indexNext (backend.dref p) (backend.dim (.fixed cap))) u) = _
  rw [st, bind_ok]
  change (do
    let ptr ← p.pointer mid
    let x ← backend.indexNext (backend.dref p) (backend.dim (.fixed cap)) mid
    return ((), (p.path.location (types := .ofEnv (fun _ => 0)) ptr).set x mid)) = _
  rw [next]
  exact inc

/-- State-passing semantics of a single traversal. -/
def walk {α σ : Type} (step : α → Stm σ .unit) : List α → Stm σ .unit
  | [] => fun s => .ok ((), s)
  | x :: xs => fun s => do
    let (_, next) ← step x s
    walk step xs next

theorem forArray [Cde.ByValue t] (xs : Array t.denote)
    (body : backend.Exp Γ t → backend.Stm Γ .unit) (s : Γ.denote) :
    backend.forArray (array (t := t) xs) body s =
      walk (fun x => body (fun _ => .ok x)) xs.toList s := by
  let step := fun (i : Nat) (state : Γ.denote) =>
    if h : i < xs.size then body (fun _ => .ok xs[i]) state else Except.error Fault.outOfBounds
  have go (ys : List t.denote) (i : Nat) (s : Γ.denote) (tail : xs.toList.drop i = ys) :
      loop step i ys.length s = walk (fun x => body (fun _ => .ok x)) ys s := by
    induction ys generalizing i s with
    | nil => rfl
    | cons x ys ih =>
      have get : xs[i]? = some x := by rw [← Array.getElem?_toList, ← List.head?_drop, tail]; rfl
      obtain ⟨hi, hx⟩ := Array.getElem?_eq_some_iff.mp get
      have rest : xs.toList.drop (i+1) = ys := by rw [← List.drop_drop, tail]; rfl
      have ok : step i = body (fun _ => .ok x) := by funext u; simp [step, hi, hx]
      simp only [List.length_cons, loop, ok, walk, ih _ _ rest]
  exact go xs.toList 0 s (by simp)

end LeanGen.Examples.Output
