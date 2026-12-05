import LeanGen.Cde

set_option autoImplicit false

namespace LeanGen.Semantics

variable {σ α : Type} {t : Cde.Ty}

/-- A location is a state projection and update, not an object expression. -/
structure Location (σ α : Type) where
  get : σ → α
  set : α → σ → σ

/-- Access an outer local after a new local has extended the state. -/
abbrev Location.weaken {τ : Type} (loc : Location σ α) : Location (τ × σ) α :=
  { get := fun s => loc.get s.2, set := fun x s => (s.1, loc.set x s.2) }

/-- Faults in the semantic interpretation of a kernel. -/
inductive Fault where
  | outOfBounds
  /-- A checked while loop exhausted its iteration budget. -/
  | timeout
  /-- Denotation of a nonterminating computation. Evaluating it runs forever. -/
  | diverged
  deriving BEq, Repr, DecidableEq

abbrev Exp (σ : Type) (t : Cde.Ty) := σ → Except Fault t.denote
abbrev Stm (σ : Type) (t : Cde.Ty) := σ → Except Fault (t.denote × σ)

@[simp] theorem bind_ok {β : Type} (x : α) (f : α → Except Fault β) :
    (Except.ok x >>= f) = f x := rfl

@[simp] theorem bind_error {β : Type} (e : Fault) (f : α → Except Fault β) :
    (Except.error e >>= f) = .error e := rfl

@[simp] theorem map_ok {β : Type} (f : α → β) (x : α) :
    f <$> (Except.ok x : Except Fault α) = .ok (f x) := rfl

@[simp] theorem pure_eq_ok (x : α) : (pure x : Except Fault α) = .ok x := rfl

/-- Execute exactly `count` iterations. Bounds are evaluated before entry. -/
def loop {m : Type → Type} [Monad m] (body : Nat → σ → m (Unit × σ)) (start : Nat) :
    Nat → σ → m (Unit × σ)
  | 0 => fun s => pure ((), s)
  | count + 1 => fun s => do
      let (_, s') ← body start s
      loop body (start + 1) count s'

section
open Lean.Order

-- Choose the bottom of the unbounded loop explicitly so that success entails termination.
local instance {β : Type} : CCPO (Except Fault β) :=
  inferInstanceAs (CCPO (FlatOrder (.error .diverged : Except Fault β)))

/-- Unbounded while loop. Both the guard and the body can return a fault. -/
def whileLoop (condition : Exp σ .bool) (body : Stm σ .unit) (s : σ) : Except Fault (Unit × σ) :=
  match condition s with
  | .error e => .error e
  | .ok false => .ok ((), s)
  | .ok true =>
    match body s with
    | .error e => .error e
    | .ok (_, next) => whileLoop condition body next
partial_fixpoint

theorem whileLoop_diverges_of_fixed_state (condition : Exp σ .bool) (body : Stm σ .unit) (s : σ)
    (hcond : condition s = .ok true) (hbody : body s = .ok ((), s)) :
    whileLoop condition body s = .error .diverged := by
  apply whileLoop.fixpoint_induct condition body (fun run => run s = .error .diverged)
  · apply admissible_apply (fun (_ : σ) (x : Except Fault (Unit × σ)) => x = .error .diverged) s
    exact admissible_flatOrder _ rfl
  · intro run ih
    simpa only [hcond, hbody] using ih

end

theorem whileLoop_step (condition : Exp σ .bool) (body : Stm σ .unit) (s next : σ)
    (hcond : condition s = .ok true) (hbody : body s = .ok ((), next)) :
    whileLoop condition body s = whileLoop condition body next := by
  rw [whileLoop.eq_1]
  simp [hcond, hbody]

theorem whileLoop_stop (condition : Exp σ .bool) (body : Stm σ .unit) (s : σ)
    (hcond : condition s = .ok false) : whileLoop condition body s = .ok ((), s) := by
  rw [whileLoop.eq_1]
  simp [hcond]

private abbrev nativeNum (k : Cde.Scalar) [Neg k.denote] [Add k.denote] [Sub k.denote]
    [Mul k.denote] [Div k.denote] [BEq k.denote] [LT k.denote] [DecidableLT k.denote] :
    Cde.Num Cde.Ty.denote k where
  lit := id
  neg := (- ·)
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  div := (· / ·)
  equal := (· == ·)
  lt x y := decide (x < y)

/-- The native Lean arithmetic selected by a scalar witness. -/
abbrev scalarNum (k : Cde.Scalar) : Cde.Num Cde.Ty.denote k :=
  match k with
  | .int .u8 | .int .u16 | .int .u32 | .int .u64
  | .int .i8 | .int .i16 | .int .i32 | .int .i64
  | .f32 | .f64 => nativeNum _

private abbrev evalNum {σ : Type} (k : Cde.Scalar) : Cde.Num (Exp σ) k where
  lit x _ := .ok x
  neg x s := do return (scalarNum k).neg (← x s)
  add x y s := do return (scalarNum k).add (← x s) (← y s)
  sub x y s := do return (scalarNum k).sub (← x s) (← y s)
  mul x y s := do return (scalarNum k).mul (← x s) (← y s)
  div x y s := do return (scalarNum k).div (← x s) (← y s)
  equal x y s := do return (scalarNum k).equal (← x s) (← y s)
  lt x y s := do return (scalarNum k).lt (← x s) (← y s)
  gt x y s := do return (scalarNum k).gt (← x s) (← y s)

/-- Interpret a bounds-checked element lookup as a semantic result. -/
abbrev readElement (value : Option α) : Except Fault α :=
  value.elim (.error .outOfBounds) .ok

/-- Both evaluators use the same expression, binding, array, and state semantics. -/
private abbrev evaluator
    (runWhile : {τ : Type} → Exp τ .bool → Stm τ .unit → Stm τ .unit) : Cde where
  Exp := Exp
  Mut := fun σ t => Location σ t.denote
  Arr := fun t => Array t.denote
  Stm := Stm
  num k {_} := evalNum k
  convert src dst x s := x s |> Functor.map (src.convert dst)
  index i _ := fun _ => .ok i
  modConst x n _ := fun s => do return (← x s) % n
  logAnd x y := fun s => do return (← x s) &&& (← y s)
  indexMin x y := fun s => do return min (← x s) (← y s)
  indexProductUpTo x y k := fun s => do return min ((← x s) * (← y s)) (← k s)
  indexDiv x y := fun s => do return (← x s) / (← y s)
  indexMod x y := fun s => do return (← x s) % (← y s)
  indexLt x y := fun s => do return decide ((← x s) < (← y s))
  and x y := fun s => do if ← x s then y s else return false
  or x y := fun s => do if ← x s then return true else y s
  indexEq x y := fun s => do return (← x s) == (← y s)
  indexNext x limit := fun s => do return min ((← x s) + 1) (← limit s)
  byteIndex x := fun s => do return (← x s).toNat
  arrayLen xs := fun _ => .ok xs.size
  arrayGet' xs i := fun s => do
    let index ← i s
    readElement xs[index]?
  dref loc := fun s => .ok (loc.get s)
  assign loc value := fun s => do return ((), loc.set (← value s) s)
  unit := fun s => pure ((), s)
  seq first second := fun s => do
    let (_, s') ← first s
    second s'
  if_ condition yes no := fun s => do
    if ← condition s then yes s else no s
  letL value body := fun s => do
    let v ← value s
    body (fun _ => .ok v) s
  newRef initial body := fun s => do
    let v ← initial s
    let (result, (_, outer)) ← body
      { get := Prod.fst, set := fun x state => (x, state.2) } (v, s)
    return (result, outer)
  weaken value := fun s => value s.2
  weakenMut loc := loc.weaken
  for_ lower upper body := fun s => do
    let lo ← lower s
    let hi ← upper s
    loop (fun i => body (fun _ => .ok i)) lo (hi - lo) s
  while_ := runWhile
  ret value := fun s => do return (← value s, s)

/-- Unbounded interpretation used by the equivalence theorems. A successful result
includes termination and valid reads. -/
abbrev backend : Cde := evaluator whileLoop

section
variable {σ : Type} {k : Cde.Scalar}

@[simp] theorem lit_apply (x : k.denote) (s : σ) : backend.lit (k := k) x s = .ok x := rfl

@[simp] theorem neg_apply (x : Exp σ (.scalar k)) (s : σ) :
    backend.neg (k := k) x s = (do return (scalarNum k).neg (← x s)) := rfl

@[simp] theorem add_apply (x y : Exp σ (.scalar k)) (s : σ) :
    backend.add (k := k) x y s = (do return (scalarNum k).add (← x s) (← y s)) := rfl

@[simp] theorem sub_apply (x y : Exp σ (.scalar k)) (s : σ) :
    backend.sub (k := k) x y s = (do return (scalarNum k).sub (← x s) (← y s)) := rfl

@[simp] theorem mul_apply (x y : Exp σ (.scalar k)) (s : σ) :
    backend.mul (k := k) x y s = (do return (scalarNum k).mul (← x s) (← y s)) := rfl

@[simp] theorem div_apply (x y : Exp σ (.scalar k)) (s : σ) :
    backend.div (k := k) x y s = (do return (scalarNum k).div (← x s) (← y s)) := rfl

@[simp] theorem equal_apply (x y : Exp σ (.scalar k)) (s : σ) :
    backend.equal (k := k) x y s = (do return (scalarNum k).equal (← x s) (← y s)) := rfl

@[simp] theorem lt_apply (x y : Exp σ (.scalar k)) (s : σ) :
    backend.lt (k := k) x y s = (do return (scalarNum k).lt (← x s) (← y s)) := rfl

@[simp] theorem gt_apply (x y : Exp σ (.scalar k)) (s : σ) :
    backend.gt (k := k) x y s = (do return (scalarNum k).gt (← x s) (← y s)) := rfl

@[simp] theorem cast_apply {dst : Cde.Scalar} (x : Exp σ (.scalar k)) (s : σ) :
    backend.cast dst (src := k) x s = (x s |> Functor.map (k.convert dst)) := rfl

end

private def checkedWhile (condition : Exp σ .bool) (body : Stm σ .unit) : Nat → Stm σ .unit
  | fuel, s => do
    if ← condition s then
      match fuel with
      | 0 => throw .timeout
      | fuel + 1 =>
        let (_, next) ← body s
        checkedWhile condition body fuel next
    else return ((), s)

/-- Diagnostic interpretation. Each while-loop invocation may enter its body up to
`fuel` times. Bounds errors propagate through nested statements independently of timeout. -/
abbrev checkedBackend (fuel : Nat) : Cde :=
  evaluator (fun condition body => checkedWhile condition body fuel)

/-- Run a closed statement and return its value or its first fault. -/
def execute (program : Stm Unit t) : Except Fault t.denote :=
  program () |> Functor.map Prod.fst

/-- A reusable loop rule: a successful indexed body implements a pure fold.
The premise covers reads only when the corresponding element exists. -/
theorem loop_eq_foldl (input : List α) (body : Nat → Stm σ .unit)
    (update : σ → α → σ)
    (hbody : ∀ i x s, input[i]? = some x → body i s = .ok ((), update s x))
    (tail : List α) (start : Nat) (s : σ) (h : (input |>.drop start) = tail) :
    loop body start tail.length s = .ok ((), tail |>.foldl update s) := by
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
theorem forArray_eq_foldl (input : Array t.denote)
    (body : backend.Exp σ t → Stm σ .unit) (update : σ → t.denote → σ)
    (hbody : ∀ x s, body (fun _ => .ok x) s = .ok ((), update s x)) (s : σ) :
    backend.forArray (t := t) input body s = .ok ((), input |>.foldl update s) := by
  change loop (fun i => backend.arrayGet (t := t) input (fun _ => .ok i) body)
    0 input.size s = _
  rw [← Array.foldl_toList]
  apply loop_eq_foldl (input |>.toList) _ update ?_ (input |>.toList) 0 s (by simp)
  intro i x state hx
  rw [Array.getElem?_toList] at hx
  simpa [Cde.arrayGet, hx] using hbody x state

/-- A successful accumulator body returns its final local value and outer state. -/
theorem withAccumulator_eq_ok (initial : t.denote)
    (body : backend.Mut (t.denote × σ) t → Stm (t.denote × σ) .unit)
    (s s' : σ) (result : t.denote)
    (hbody : body { get := Prod.fst, set := fun value state => (value, state.2) }
      (initial, s) = .ok ((), (result, s'))) :
    backend.withAccumulator (t := t) (fun _ => .ok initial) body s = .ok (result, s') := by
  simp [Cde.withAccumulator, hbody]

end LeanGen.Semantics
