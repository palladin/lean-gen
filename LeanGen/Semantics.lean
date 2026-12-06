import LeanGen.Cde

set_option autoImplicit false

namespace LeanGen.Semantics

variable {σ α : Type} {t : Cde.Ty}

/-- A location is a state projection and update, not an object expression. -/
abbrev Location := Cde.Location

/-- Access an outer local after a new local has extended the state. -/
abbrev Location.weaken {τ : Type} (loc : Location σ α) : Location (τ × σ) α :=
  Cde.Suffix.location (.under .here) loc

/-- Faults in the semantic interpretation of a kernel. -/
inductive Fault where
  | outOfBounds
  /-- A named procedure could not be linked or applied with its declared parameters. -/
  | invalidProcedure (message : String)
  /-- A checked while loop exhausted its iteration budget. -/
  | timeout
  /-- Denotation of a nonterminating computation. Evaluating it runs forever. -/
  | diverged
  deriving BEq, Repr, DecidableEq

abbrev ExpWith (env : Cde.Dim.Env) (memory σ : Type) (t : Cde.Ty) :=
  σ → Except Fault (t.denoteWith (.ofEnv env memory))
abbrev StmWith (env : Cde.Dim.Env) (memory σ : Type) (t : Cde.Ty) :=
  σ → Except Fault (t.denoteWith (.ofEnv env memory) × σ)
abbrev ExpIn (env : Cde.Dim.Env) := ExpWith env Unit
abbrev StmIn (env : Cde.Dim.Env) := StmWith env Unit
abbrev Exp := ExpIn (fun _ => 0)
abbrev Stm := StmIn (fun _ => 0)

@[simp] theorem bind_ok {β : Type} (x : α) (f : α → Except Fault β) :
    (Except.ok x >>= f) = f x := rfl

@[simp] theorem bind_error {β : Type} (e : Fault) (f : α → Except Fault β) :
    (Except.error e >>= f) = .error e := rfl

@[simp] theorem map_ok {β : Type} (f : α → β) (x : α) :
    f <$> (Except.ok x : Except Fault α) = .ok (f x) := rfl

@[simp] theorem pure_eq_ok (x : α) : (pure x : Except Fault α) = .ok x := rfl

@[simp] theorem throw_eq_error (e : Fault) : (throw e : Except Fault α) = .error e := rfl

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

private abbrev evalNum (env : Cde.Dim.Env) (memory : Type) {σ : Type} (k : Cde.Scalar) :
    Cde.Num (ExpWith env memory σ) k where
  lit x _ := .ok x
  neg x s := do return (scalarNum k).neg (← x s)
  add x y s := do return (scalarNum k).add (← x s) (← y s)
  sub x y s := do return (scalarNum k).sub (← x s) (← y s)
  mul x y s := do return (scalarNum k).mul (← x s) (← y s)
  div x y s := do return (scalarNum k).div (← x s) (← y s)
  equal x y s := do return (scalarNum k).equal (← x s) (← y s)
  lt x y s := do return (scalarNum k).lt (← x s) (← y s)
  gt x y s := do return (scalarNum k).gt (← x s) (← y s)

@[simp] private abbrev boundedSize (value limit : Nat) : Cde.SizeOverflow → Except Fault Nat
  | .reject => if value ≤ limit then .ok value else .error .outOfBounds
  | .clamp => .ok (min value limit)

private abbrev evalSizes (env : Cde.Dim.Env) (memory : Type) {σ : Type} :
    Cde.SizeOps (ExpWith env memory σ) where
  add x y limit overflow s := do boundedSize ((← x s) + (← y s)) (← limit s) overflow
  distance start stop s := do
    let lo ← start s
    let hi ← stop s
    if lo ≤ hi then return hi - lo else throw .outOfBounds
  mul x y limit overflow s := do boundedSize ((← x s) * (← y s)) (← limit s) overflow
  div x y s := do return (← x s) / (← y s)
  mod x y s := do return (← x s) % (← y s)
  lt x y s := do return decide ((← x s) < (← y s))
  equal x y s := do return (← x s) == (← y s)
  ofByte x s := do return (← x s).toNat
  toUInt64 x s := do return (← x s).toUInt64

/-- Interpret a bounds-checked element lookup as a semantic result. -/
abbrev readElement (value : Option α) : Except Fault α :=
  value.elim (.error .outOfBounds) .ok

/-- Evaluate aggregate initializer leaves in row-major order. -/
def evalInitializer {env : Cde.Dim.Env} {memory : Type} {u : Cde.Ty} (s : σ) :
    Cde.Initializer (ExpWith env memory σ) u → Except Fault (u.denoteWith (.ofEnv env memory))
  | @Cde.Initializer.value _ _ _ x => x s
  | .array elements => Vector.ofFnM fun i => evalInitializer s (elements i)

/-- Selecting an array element yields a lens into the original vector. -/
def elementLocation {n : Nat} (array : Location σ (Vector α n)) (i : Fin n) :
    Location σ α where
  get s := (array.get s)[i]
  set x s := array.set ((array.get s).set i x) s
  get_set x s := by simp [array.get_set]

/-- Both evaluators use the same expression, binding, array, and state semantics. -/
private abbrev evaluator (env : Cde.Dim.Env) (memory : Type)
    (runWhile : {τ : Type} → Exp τ .bool → Stm τ .unit → Stm τ .unit) : Cde where
  dimTypes := .ofEnv env memory
  Exp := ExpWith env memory
  Stm := StmWith env memory
  num k {_} := evalNum env memory k
  sizeOps {_} := evalSizes env memory
  convert src dst x s := x s |> Functor.map (src.convert dst)
  modConst x n _ := fun s => do return (← x s) % n
  logAnd x y := fun s => do return (← x s) &&& (← y s)
  and x y := fun s => do if ← x s then y s else return false
  or x y := fun s => do if ← x s then return true else y s
  cond p yes no s := do if ← p s then yes s else no s
  check p x s := do if ← p s then x s else throw .outOfBounds
  dim n := fun _ => .ok (n.eval env)
  fin i := fun _ => .ok i
  checkFin n i := fun s => do
    let j ← i s
    if h : j < n.eval env then return ⟨j, h⟩ else throw .outOfBounds
  forFin n body := fun s => loop (fun i state =>
    if h : i < n.eval env then body (fun _ => .ok ⟨i, h⟩) state else throw .outOfBounds) 0 (n.eval env) s
  arrayGet' xs i := fun s => do return (← xs s)[← i s]
  borrow {_ t _} path here p := fun s => do
    let α := t.denoteWith (.ofEnv env memory)
    return cast (congrArg (fun σ => Location σ α) here.denotes.symm) (path.location (← p s))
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
    let α := t.denoteWith (.ofEnv env memory)
    let loc : Location _ α := Cde.Location.fst
    let (result, (_, outer)) ← body (fun _ => .ok (cast
      (congrArg (fun σ => Location σ α) r.denotes.symm) loc)) (v, s)
    return (result, outer)
  newArray {_ t _ n} _ _ _ r _ initial body := fun s => do
    let v ← evalInitializer s initial
    let α := Vector (t.denoteWith (.ofEnv env memory)) n
    let loc : Location _ α := Cde.Location.fst
    let (result, (_, outer)) ← body (fun _ => .ok (cast
      (congrArg (fun σ => Location σ α) r.denotes.symm) loc)) (v, s)
    return (result, outer)
  weaken value := fun s => value s.2
  for_ lower upper body := fun s => do
    let lo ← lower s
    let hi ← upper s
    loop (fun i => body (fun _ => .ok i)) lo (hi - lo) s
  while_ := runWhile
  ret value := fun s => do return (← value s, s)

/-- Unbounded interpretation. For pointer-bearing inputs, supply the type of the caller's
store and apply the kernel statement to its initial value to obtain both result and final store. -/
abbrev backendWith (env : Cde.Dim.Env) (memory : Type := Unit) : Cde := evaluator env memory whileLoop
abbrev backend : Cde := backendWith (fun _ => 0)

/-- Embed a native array as an expression with its exact size. -/
abbrev array (xs : Array t.denote) : backend.Exp σ (.array (.fixed xs.size) t) :=
  fun _ => .ok xs.toVector

abbrev localOf [r : Cde.RegionOf backend.dimTypes σ] (x : Location σ t.denote) : Cde.Local backend σ t :=
  ⟨r.region, r.denotes.symm ▸ .here, fun _ => .ok (cast (congrArg (fun s => Location s t.denote) r.denotes.symm) x)⟩

/-- A raw cursor checked against an input gives exactly Lean's ordinary optional lookup. -/
@[simp] theorem getAtIndex_const (xs : Array t.denote) (i : Nat) (s : σ) :
    backend.getAtIndex (array (t := t) xs) (fun _ => .ok i) s = readElement xs[i]? := by
  by_cases h : i < xs.size <;> simp [Cde.getAtIndex, array, Cde.Dim.eval, h, readElement] <;> rfl

@[simp] theorem getAtIndex_array (xs : Array t.denote) (idx : Exp σ .index) (s : σ) :
    backend.getAtIndex (array (t := t) xs) idx s = (do let i ← idx s; readElement xs[i]?) := by
  cases h : idx s with
  | error e => simp [Cde.getAtIndex, array, h]
  | ok i =>
    have eq := getAtIndex_const (t := t) xs i s
    simpa [Cde.getAtIndex, array, h] using eq

@[simp] theorem weaken_array {τ : Type} (xs : Array t.denote) :
    backend.weaken (τ := τ) (array (σ := σ) (t := t) xs) = array xs := rfl

@[simp] theorem index_apply (env : Cde.Dim.Env) (n : Nat) (fits : n < USize.size) (s : σ) :
    (backendWith env).index n fits s = .ok n := rfl

section
variable {env : Cde.Dim.Env}

@[simp] theorem cond_apply [Cde.ByValue t] (p : ExpIn env σ .bool) (yes no : ExpIn env σ t) (s : σ) :
    (backendWith env).cond p yes no s = (do if ← p s then yes s else no s) := rfl

@[simp] theorem check_apply [Cde.ByValue t] (p : ExpIn env σ .bool) (x : ExpIn env σ t) (s : σ) :
    (backendWith env).check p x s = (do if ← p s then x s else throw .outOfBounds) := rfl

@[simp] theorem indexDiv_apply (x y : ExpIn env σ .index) (s : σ) :
    (backendWith env).indexDiv x y s = (do return (← x s) / (← y s)) := rfl

@[simp] theorem indexMod_apply (x y : ExpIn env σ .index) (s : σ) :
    (backendWith env).indexMod x y s = (do return (← x s) % (← y s)) := rfl

@[simp] theorem indexLt_apply (x y : ExpIn env σ .index) (s : σ) :
    (backendWith env).indexLt x y s = (do return decide ((← x s) < (← y s))) := rfl

@[simp] theorem indexEq_apply (x y : ExpIn env σ .index) (s : σ) :
    (backendWith env).indexEq x y s = (do return (← x s) == (← y s)) := rfl

@[simp] theorem byteIndex_apply (x : ExpIn env σ .u8) (s : σ) :
    (backendWith env).byteIndex x s = (do return (← x s).toNat) := rfl

@[simp] theorem indexMin_apply (x y : ExpIn env σ .index) (s : σ) :
    (backendWith env).indexMin x y s = (do return min (← x s) (← y s)) := by
  cases hx : x s <;> cases hy : y s <;> simp [Cde.indexMin, hx, hy]
  rename_i a b
  by_cases h : a < b
  · simp [h, Nat.min_eq_left (Nat.le_of_lt h)]
  · simp [h, Nat.min_eq_right (Nat.le_of_not_gt h)]

@[simp] theorem indexNext_apply (i limit : ExpIn env σ .index) (s : σ) :
    (backendWith env).indexNext i limit s = (do return min ((← i s) + 1) (← limit s)) := rfl

@[simp] theorem indexProductUpTo_apply (x y limit : ExpIn env σ .index) (s : σ) :
    (backendWith env).indexProductUpTo x y limit s = (do return min ((← x s) * (← y s)) (← limit s)) := rfl

@[simp] theorem indexBound_apply (i bound : ExpIn env σ .index) (s : σ) :
    (backendWith env).indexBound i bound s = (do
      let n ← i s
      if n < (← bound s) then return n else throw .outOfBounds) := by
  cases hi : i s <;> cases hb : bound s <;> simp [Cde.indexBound, hi, hb]

@[simp] theorem indexSpan_apply (start stop length : ExpIn env σ .index) (s : σ) :
    (backendWith env).indexSpan start stop length s = (do
      let lo ← start s
      let hi ← stop s
      let n ← length s
      if lo ≤ hi ∧ hi ≤ n then return hi - lo else throw .outOfBounds) := by
  cases hs : start s <;> cases ht : stop s <;> cases hn : length s <;>
    simp [Cde.indexSpan, hs, ht, hn]
  rename_i lo hi n
  change Nat at lo hi n
  by_cases h : hi < n
  · simp [h, Nat.le_of_lt h]
  · by_cases eq : hi = n
    · simp [eq]
    · have outside : ¬ hi ≤ n := by omega
      simp [h, eq, outside]

@[simp] theorem indexMulAdd_apply (a b c limit : ExpIn env σ .index) (s : σ) :
    (backendWith env).indexMulAdd a b c limit s = (do
      let offset := (← a s) * (← b s) + (← c s)
      if offset ≤ (← limit s) then return offset else throw .outOfBounds) := by
  cases ha : a s <;> cases hb : b s <;> cases hc : c s <;> cases hl : limit s <;>
    simp [Cde.indexMulAdd, ha, hb, hc, hl]
  rename_i x y z n
  change Nat at x y z n
  by_cases hz : z ≤ n
  · have fits : x * y ≤ n - z ↔ x * y + z ≤ n := by omega
    by_cases h : x * y + z ≤ n <;> simp [hz, fits, h]
  · have outside : ¬ x * y + z ≤ n := by omega
    simp [hz, outside]

end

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
abbrev checkedBackend (fuel : Nat) (memory : Type := Unit) (env : Cde.Dim.Env := fun _ => 0) : Cde :=
  evaluator env memory (fun condition body => checkedWhile condition body fuel)

/-- Run a closed statement and return its value or its first fault. -/
def execute (program : Stm Unit t) : Except Fault t.denote :=
  program () |> Functor.map Prod.fst

/-- Run with the supplied dimensions and caller store. Closed kernels start with the empty stack. -/
def executeWith (env : Cde.Dim.Env) {u : Cde.Ty} {memory : Type}
    (program : StmWith env memory memory u) (initial : memory := by exact ()) :
    Except Fault (u.denoteWith (.ofEnv env memory)) := (program initial).map Prod.fst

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
  simp [Cde.Dim.eval, hi]
  change body (fun _ => .ok input[i]) state = _
  rw [he]
  exact hbody x state

private theorem sameLocation {α a b : Type} (eq : a = b) (x : Location b α) :
    (eq.symm ▸ (Cde.Suffix.here : Cde.Suffix b b) : Cde.Suffix a b).location
      (cast (congrArg (fun s => Location s α) eq.symm) x) = x := by cases eq; rfl

@[simp] theorem dref_localOf [r : Cde.RegionOf backend.dimTypes σ] [Cde.ByValue t]
    (x : Location σ t.denote) (s : σ) : backend.dref (localOf x) s = .ok (x.get s) := by
  change .ok ((Cde.Suffix.location _ _).get s) = Except.ok (ε := Fault) _
  rw [sameLocation r.denotes x]

@[simp] theorem assign_localOf [r : Cde.RegionOf backend.dimTypes σ] [Cde.ByValue t]
    (x : Location σ t.denote) (v : Exp σ t) (s : σ) :
    backend.assign (localOf x) v s = (do let a ← v s; return ((), x.set a s)) := by
  change (do let a ← v s; pure ((), (Cde.Suffix.location _ _).set a s)) = _
  rw [sameLocation r.denotes x]

/-- A successful accumulator body returns its final local value and outer state. -/
theorem withAccumulator_eq_ok [Cde.ByValue t] [Cde.Live σ backend.dimTypes t] [Cde.RegionOf backend.dimTypes (t.denote × σ)] (initial : t.denote)
    (body : Cde.Local backend (t.denote × σ) t → Stm (t.denote × σ) .unit)
    (s s' : σ) (result : t.denote)
    (hbody : body (localOf Cde.Location.fst)
      (initial, s) = .ok ((), (result, s'))) :
    backend.withAccumulator (t := t) (fun _ => .ok initial) body s = .ok (result, s') := by
  let loc : Location (t.denote × σ) t.denote := Cde.Location.fst
  change (do
    let out ← (do
      let step ← body (localOf loc) (initial, s)
      let v ← backend.dref (localOf loc) step.2
      return (v, step.2))
    pure (out.1, out.2.2)) = _
  rw [show body (localOf loc) (initial, s) = _ from hbody]
  simp [loc]

end LeanGen.Semantics
