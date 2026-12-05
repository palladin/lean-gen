import LeanGen.Cde

set_option autoImplicit false

namespace LeanGen.Semantics

variable {σ α : Type}

/-- A location is a state projection and update, not an object expression. -/
structure Location (σ α : Type) where
  get : σ → α
  set : α → σ → σ

abbrev Exp (σ α : Type) := σ → Option α
abbrev Stm (σ α : Type) := σ → Option (α × σ)

/-- Execute exactly `count` iterations. Bounds are evaluated before entry. -/
def loop (body : Nat → Stm σ Unit) (start : Nat) : Nat → Stm σ Unit
  | 0 => fun s => some ((), s)
  | count + 1 => fun s => do
      let (_, s') ← body start s
      loop body (start + 1) count s'

/-- Direct state semantics of the final interface. Out-of-bounds array reads
return `none`; they are not silently assigned a default value. -/
abbrev backend : Cde where
  Exp := Exp
  Mut := Location
  Arr := Array
  Stm := Stm
  u32 x := fun _ => some x
  index i _ := fun _ => some i
  add x y := fun s => do return (← x s) + (← y s)
  mul x y := fun s => do return (← x s) * (← y s)
  modConst x n _ := fun s => do return (← x s) % n
  gt x y := fun s => do return decide ((← x s) > (← y s))
  logAnd x y := fun s => do return (← x s) &&& (← y s)
  equal x y := fun s => do return (← x s) == (← y s)
  arrayLen xs := fun _ => some xs.size
  arrayGet' xs i := fun s => do xs[← i s]?
  dref loc := fun s => some (loc.get s)
  assign loc value := fun s => do return ((), loc.set (← value s) s)
  unit := fun s => some ((), s)
  seq first second := fun s => do
    let (_, s') ← first s
    second s'
  if_ condition yes no := fun s => do
    if ← condition s then yes s else no s
  letL value body := fun s => do
    let v ← value s
    body (fun _ => some v) s
  newRef initial body := fun s => do
    let v ← initial s
    let (result, (_, outer)) ← body
      { get := Prod.fst, set := fun x state => (x, state.2) } (v, s)
    return (result, outer)
  weaken value := fun s => value s.2
  weakenMut loc :=
    { get := fun s => loc.get s.2
      set := fun x s => (s.1, loc.set x s.2) }
  for_ lower upper body := fun s => do
    let lo ← lower s
    let hi ← upper s
    loop (fun i => body (fun _ => some i)) lo (hi - lo) s
  ret value := fun s => do return (← value s, s)

def execute (program : backend.Stm Unit α) : Option α :=
  program () |>.map Prod.fst

/-- A reusable loop rule: a successful indexed body implements a pure fold.
The premise covers reads only when the corresponding element exists. -/
theorem loop_eq_foldl (input : List α) (body : Nat → Stm σ Unit)
    (update : σ → α → σ)
    (hbody : ∀ i x s, input[i]? = some x → body i s = some ((), update s x))
    (tail : List α) (start : Nat) (s : σ) (h : (input |>.drop start) = tail) :
    loop body start tail.length s = some ((), tail |>.foldl update s) := by
  induction tail generalizing start s with
  | nil => rfl
  | cons x xs ih =>
    have hget : input[start]? = some x := by
      rw [← List.head?_drop, h]
      rfl
    have htail : (input |>.drop (start + 1)) = xs := by
      rw [← List.drop_drop, h]
      rfl
    simp only [List.length_cons, loop, hbody start x s hget]
    simpa using ih (start + 1) (update s x) htail

/-- An array traversal implements a pure fold when its element body implements
the corresponding state update. Each value is bound before the body executes. -/
theorem forArray_eq_foldl (input : Array UInt32)
    (body : backend.Exp σ UInt32 → Stm σ Unit) (update : σ → UInt32 → σ)
    (hbody : ∀ x s, body (fun _ => some x) s = some ((), update s x)) (s : σ) :
    backend.forArray input body s = some ((), input |>.foldl update s) := by
  change loop (fun i => backend.arrayGet input (fun _ => some i) body)
    0 input.size s = _
  rw [← Array.foldl_toList]
  apply loop_eq_foldl (input |>.toList) _ update ?_ (input |>.toList) 0 s (by simp)
  intro i x state hx
  rw [Array.getElem?_toList] at hx
  simpa [Cde.arrayGet, hx] using hbody x state

/-- A successful accumulator body returns its final local value and outer state. -/
theorem withAccumulator_eq_some (initial : UInt32)
    (body : backend.Mut (UInt32 × σ) UInt32 → Stm (UInt32 × σ) Unit)
    (s s' : σ) (result : UInt32)
    (hbody : body { get := Prod.fst, set := fun value state => (value, state.2) }
      (initial, s) = some ((), (result, s'))) :
    backend.withAccumulator (backend.u32 initial) body s = some (result, s') := by
  simp [Cde.withAccumulator, hbody]

end LeanGen.Semantics
