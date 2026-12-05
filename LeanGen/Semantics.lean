import LeanGen.Cde

set_option autoImplicit false

namespace LeanGen.Semantics

variable {σ α : Type} {t : Cde.Ty}

/-- A location is a state projection and update, not an object expression. -/
abbrev Location := Cde.Location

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

abbrev ExpIn (env : Cde.Extent.Env) (σ : Type) (t : Cde.Ty) := σ → Except Fault (t.denoteIn env)
abbrev StmIn (env : Cde.Extent.Env) (σ : Type) (t : Cde.Ty) := σ → Except Fault (t.denoteIn env × σ)
abbrev Exp := ExpIn (fun _ => 0)
abbrev Stm := StmIn (fun _ => 0)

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

private abbrev evalNum (env : Cde.Extent.Env) {σ : Type} (k : Cde.Scalar) : Cde.Num (ExpIn env σ) k where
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

/-- Evaluate aggregate initializer leaves in row-major order. -/
def evalInitializer {env : Cde.Extent.Env} {u : Cde.Ty} (s : σ) :
    Cde.Initializer (ExpIn env σ) u → Except Fault (u.denoteIn env)
  | @Cde.Initializer.value _ _ _ x => x s
  | .array elements => Vector.ofFnM fun i => evalInitializer s (elements i)

/-- Selecting an array element yields a lens into the original vector. -/
def elementLocation {n : Nat} (array : Location σ (Vector α n)) (i : Fin n) :
    Location σ α where
  get s := (array.get s)[i]
  set x s := array.set ((array.get s).set i x) s

/-- Both evaluators use the same expression, binding, array, and state semantics. -/
private abbrev evaluator (env : Cde.Extent.Env)
    (runWhile : {τ : Type} → Exp τ .bool → Stm τ .unit → Stm τ .unit) : Cde where
  sizes := env
  Exp := ExpIn env
  Stm := StmIn env
  num k {_} := evalNum env k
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
  indexBound i bound := fun s => do
    let x ← i s
    if x < (← bound s) then return x else throw .outOfBounds
  indexSpan lo hi extent := fun s => do
    let start ← lo s
    let stop ← hi s
    if start ≤ stop ∧ stop ≤ (← extent s) then return stop - start else throw .outOfBounds
  indexMulAdd a b c limit := fun s => do
    let x := (← a s) * (← b s) + (← c s)
    if x ≤ (← limit s) then return x else throw .outOfBounds
  extent n := fun _ => .ok (n.eval env)
  fin i := fun _ => .ok i
  checkFin n i := fun s => do
    let j ← i s
    if h : j < n.eval env then return ⟨j, h⟩ else throw .outOfBounds
  forFin n body := fun s => loop (fun i state =>
    if h : i < n.eval env then body (fun _ => .ok ⟨i, h⟩) state else throw .outOfBounds) 0 (n.eval env) s
  arrayGet' xs i := fun s => do return (← xs s)[← i s]
  borrow {_ t _} path here p := fun s => do
    return cast (congrArg (fun σ => Location σ (t.denoteIn env)) here.denotes.symm) (path.location (← p s))
  load p := fun s => do return (Cde.Suffix.location inferInstance (← p s)).get s
  store p x := fun s => do return ((), (Cde.Suffix.location inferInstance (← p s)).set (← x s) s)
  elementAddr p i := fun s => do return elementLocation (← p s) (← i s)
  unit := fun s => pure ((), s)
  seq first second := fun s => do
    let (_, s') ← first s
    second s'
  if_ condition yes no := fun s => do
    if ← condition s then yes s else no s
  letL value body := fun s => do
    let v ← value s
    body (fun _ => .ok v) s
  newRef {_ t _} _ _ _ r initial body := fun s => do
    let v ← initial s
    let loc : Location _ (t.denoteIn env) := ⟨Prod.fst, fun x state => (x, state.2)⟩
    let (result, (_, outer)) ← body (fun _ => .ok (cast
      (congrArg (fun σ => Location σ (t.denoteIn env)) r.denotes.symm) loc)) (v, s)
    return (result, outer)
  newArray {_ t _ n} _ _ _ r _ initial body := fun s => do
    let v ← evalInitializer s initial
    let loc : Location _ (Vector (t.denoteIn env) n) := ⟨Prod.fst, fun x state => (x, state.2)⟩
    let (result, (_, outer)) ← body (fun _ => .ok (cast
      (congrArg (fun σ => Location σ (Vector (t.denoteIn env) n)) r.denotes.symm) loc)) (v, s)
    return (result, outer)
  weaken value := fun s => value s.2
  for_ lower upper body := fun s => do
    let lo ← lower s
    let hi ← upper s
    loop (fun i => body (fun _ => .ok i)) lo (hi - lo) s
  while_ := runWhile
  ret value := fun s => do return (← value s, s)

/-- Unbounded interpretation used by the equivalence theorems. A successful result
includes termination and valid reads. -/
abbrev backendWith (env : Cde.Extent.Env) : Cde := evaluator env whileLoop
abbrev backend : Cde := backendWith (fun _ => 0)

/-- Embed a native array as an expression with its exact size. -/
abbrev array (xs : Array t.denote) : backend.Exp σ (.array (.fixed xs.size) t) :=
  fun _ => .ok xs.toVector

abbrev localOf [r : Cde.RegionOf backend.sizes σ] (x : Location σ t.denote) : Cde.Local backend σ t :=
  ⟨r.region, r.denotes.symm ▸ .here, fun _ => .ok (cast (congrArg (fun s => Location s t.denote) r.denotes.symm) x)⟩

/-- A raw cursor checked against an input gives exactly Lean's ordinary optional lookup. -/
@[simp] theorem getAtIndex_const (xs : Array t.denote) (i : Nat) (s : σ) :
    backend.getAtIndex (array (t := t) xs) (fun _ => .ok i) s = readElement xs[i]? := by
  by_cases h : i < xs.size <;> simp [Cde.getAtIndex, array, Cde.Extent.eval, h, readElement] <;> rfl

@[simp] theorem getAtIndex_array (xs : Array t.denote) (idx : Exp σ .index) (s : σ) :
    backend.getAtIndex (array (t := t) xs) idx s = (do let i ← idx s; readElement xs[i]?) := by
  cases h : idx s with
  | error e => simp [Cde.getAtIndex, array, h]
  | ok i =>
    have eq := getAtIndex_const (t := t) xs i s
    simpa [Cde.getAtIndex, array, h] using eq

@[simp] theorem weaken_array {τ : Type} (xs : Array t.denote) :
    backend.weaken (τ := τ) (array (σ := σ) (t := t) xs) = array xs := rfl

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
  evaluator (fun _ => 0) (fun condition body => checkedWhile condition body fuel)

/-- Run a closed statement and return its value or its first fault. -/
def execute (program : Stm Unit t) : Except Fault t.denote :=
  program () |> Functor.map Prod.fst

def executeWith (env : Cde.Extent.Env) {u : Cde.Ty} (program : StmIn env Unit u) :
    Except Fault (u.denoteIn env) := (program ()).map Prod.fst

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
theorem forArray_eq_foldl [Cde.ByValue t] (input : Array t.denote)
    (body : backend.Exp σ t → Stm σ .unit) (update : σ → t.denote → σ)
    (hbody : ∀ x s, body (fun _ => .ok x) s = .ok ((), update s x)) (s : σ) :
    backend.forArray (array (t := t) input) body s = .ok ((), input |>.foldl update s) := by
  change loop _ 0 input.size s = _
  rw [← Array.foldl_toList]
  apply loop_eq_foldl input.toList _ update ?_ input.toList 0 s (by simp)
  intro i x state hx
  rw [Array.getElem?_toList] at hx
  obtain ⟨hi, he⟩ := Array.getElem?_eq_some_iff.mp hx
  simp [Cde.Extent.eval, hi]
  change body (fun _ => .ok input[i]) state = _
  rw [he]
  exact hbody x state

private theorem sameLocation {α a b : Type} (eq : a = b) (x : Location b α) :
    (eq.symm ▸ (Cde.Suffix.here : Cde.Suffix b b) : Cde.Suffix a b).location
      (cast (congrArg (fun s => Location s α) eq.symm) x) = x := by cases eq; rfl

@[simp] theorem dref_localOf [r : Cde.RegionOf backend.sizes σ] [Cde.ByValue t]
    (x : Location σ t.denote) (s : σ) : backend.dref (localOf x) s = .ok (x.get s) := by
  change .ok ((Cde.Suffix.location _ _).get s) = Except.ok (ε := Fault) _
  rw [sameLocation r.denotes x]

@[simp] theorem assign_localOf [r : Cde.RegionOf backend.sizes σ] [Cde.ByValue t]
    (x : Location σ t.denote) (v : Exp σ t) (s : σ) :
    backend.assign (localOf x) v s = (do let a ← v s; return ((), x.set a s)) := by
  change (do let a ← v s; pure ((), (Cde.Suffix.location _ _).set a s)) = _
  rw [sameLocation r.denotes x]

/-- A successful accumulator body returns its final local value and outer state. -/
theorem withAccumulator_eq_ok [Cde.ByValue t] [Cde.Live σ backend.sizes t] [Cde.RegionOf backend.sizes (t.denote × σ)] (initial : t.denote)
    (body : Cde.Local backend (t.denote × σ) t → Stm (t.denote × σ) .unit)
    (s s' : σ) (result : t.denote)
    (hbody : body (localOf ⟨Prod.fst, fun value state => (value, state.2)⟩)
      (initial, s) = .ok ((), (result, s'))) :
    backend.withAccumulator (t := t) (fun _ => .ok initial) body s = .ok (result, s') := by
  let loc : Location (t.denote × σ) t.denote := ⟨Prod.fst, fun v st => (v, st.2)⟩
  change (do
    let out ← (do
      let step ← body (localOf loc) (initial, s)
      let v ← backend.dref (localOf loc) step.2
      return (v, step.2))
    pure (out.1, out.2.2)) = _
  rw [show body (localOf loc) (initial, s) = _ from hbody]
  simp [loc]

end LeanGen.Semantics
