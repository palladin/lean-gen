import LeanGen.Cde

set_option autoImplicit false

namespace LeanGen.Semantics

variable {σ α : Type} {Γ : Cde.Region} {t : Cde.Ty}

/-- Remainder follows Lean's fixed-width signed and unsigned integers. -/
def intMod : (k : Cde.IntType) → k.denote → k.denote → k.denote
  | .u8 | .u16 | .u32 | .u64 | .i8 | .i16 | .i32 | .i64 => (· % ·)

/-- Fixed-width bit operations. Only the low six bits of a word shift count matter. -/
def bitwise {k : Cde.IntType} (op : Cde.BitOp k) : k.denote → k.denote → k.denote :=
  match k, op with
  | .u8, .and | .u16, .and | .u32, .and | .u64, .and
  | .i8, .and | .i16, .and | .i32, .and | .i64, .and => (· &&& ·)
  | .u8, .or | .u16, .or | .u32, .or | .u64, .or
  | .i8, .or | .i16, .or | .i32, .or | .i64, .or => (· ||| ·)
  | .u8, .xor | .u16, .xor | .u32, .xor | .u64, .xor
  | .i8, .xor | .i16, .xor | .i32, .xor | .i64, .xor => (· ^^^ ·)
  | .u64, .shl => (· <<< ·)
  | .u64, .shr => (· >>> ·)
  | .i64, .sar => fun x y => Int64.ofBitVec (x.toBitVec.sshiftRight (y.toBitVec.toNat % 64))

/-- A location is a state projection and update, not an object expression. -/
abbrev Location := Cde.Location

/-- Access an outer local after a new local has extended the state. -/
abbrev Location.weaken {τ : Type} (loc : Location σ α) : Location (τ × σ) α :=
  ⟨fun s => loc.get s.2, fun v s => (s.1, loc.set v s.2), fun v s => loc.get_set v s.2⟩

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
  · intro run _ ih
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

/-- Finite execution of an unbounded source loop, including faults from either the guard or body. -/
inductive WhileTrace (test : Exp σ .bool) (body : Stm σ .unit) :
    σ → Except Fault (Unit × σ) → Prop where
  | stop {s} : test s = .ok false → WhileTrace test body s (.ok ((), s))
  | testFault {s f} : test s = .error f → WhileTrace test body s (.error f)
  | bodyFault {s f} : test s = .ok true → body s = .error f → WhileTrace test body s (.error f)
  | step {s next result} : test s = .ok true → body s = .ok ((), next) →
      WhileTrace test body next result → WhileTrace test body s result

theorem WhileTrace.to_whileLoop {test : Exp σ .bool} {body : Stm σ .unit} {s : σ} {result}
    (trace : WhileTrace test body s result) : whileLoop test body s = result := by
  induction trace with
  | stop h => exact whileLoop_stop _ _ _ h
  | testFault h => rw [whileLoop.eq_1, h]
  | bodyFault h b => rw [whileLoop.eq_1, h, b]
  | step h b _ ih => exact (whileLoop_step _ _ _ _ h b).trans ih

section
open Lean.Order
local instance {β : Type} : CCPO (Except Fault β) :=
  inferInstanceAs (CCPO (FlatOrder (.error .diverged : Except Fault β)))

/-- Every nondivergent outcome of the least fixed point has a finite trace. -/
theorem whileLoop_trace {test : Exp σ .bool} {body : Stm σ .unit} {s : σ} {result}
    (runs : whileLoop test body s = result) (terminates : result ≠ .error .diverged) :
    WhileTrace test body s result := by
  subst result
  suffices ∀ s, whileLoop test body s ≠ .error .diverged → WhileTrace test body s (whileLoop test body s) from
    this s terminates
  apply whileLoop.fixpoint_induct test body (fun run => ∀ s, run s ≠ .error .diverged → WhileTrace test body s (run s))
  · apply admissible_pi_apply (fun (t : σ) (v : Except Fault (Unit × σ)) =>
      v ≠ .error .diverged → WhileTrace test body t v)
    intro state
    apply admissible_flatOrder
    exact fun h => (h rfl).elim
  · intro run _ ih state
    cases guard : test state with
    | error e => simp only [guard]; exact fun _ => .testFault guard
    | ok b => cases b with
      | false => simp only [guard]; exact fun _ => .stop guard
      | true => cases step : body state with
        | error e => simp only [guard, step]; exact fun _ => .bodyFault guard step
        | ok value =>
          obtain ⟨u, next⟩ := value
          cases u
          simp only [guard, step]
          exact fun h => .step guard step (ih _ h)

/-- A loop diverges exactly when no finite trace produces a nondivergent observation. -/
theorem whileLoop_diverges_iff {test : Exp σ .bool} {body : Stm σ .unit} {s : σ} :
    whileLoop test body s = .error .diverged ↔
      ∀ result, WhileTrace test body s result → result = .error .diverged := by
  constructor
  · intro h _ t
    exact t.to_whileLoop.symm.trans h
  · intro h
    by_cases eq : whileLoop test body s = .error .diverged
    · exact eq
    · exact h _ (whileLoop_trace rfl eq)
end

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
  | @Cde.Initializer.last _ _ _ _ x => do return (← evalInitializer s x, ())
  | @Cde.Initializer.cons _ _ _ _ _ _ _ x xs => do return (← evalInitializer s x, ← evalInitializer s xs)

/-- Each projected update preserves the other component of the record. -/
def firstLocation {β : Type} (p : Location σ (α × β)) : Location σ α where
  get s := (p.get s).1
  set x s := p.set (x, (p.get s).2) s
  get_set x s := by simp [p.get_set]

def restLocation {β : Type} (p : Location σ (α × β)) : Location σ β where
  get s := (p.get s).2
  set x s := p.set ((p.get s).1, x) s
  get_set x s := by simp [p.get_set]

def fieldLocation {types : Cde.Dim.Types} {s t : Cde.Ty} :
    Cde.Field s t → Location σ (s.denoteWith types) → Location σ (t.denoteWith types)
  | .here, p => firstLocation p
  | .there f, p => fieldLocation f (restLocation p)

/-- Selecting an array element yields a lens into the original vector. -/
def elementLocation {n : Nat} (array : Location σ (Vector α n)) (i : Fin n) :
    Location σ α where
  get s := (array.get s)[i]
  set x s := array.set ((array.get s).set i x) s
  get_set x s := by simp [array.get_set]

private abbrev writeThrough {home : Type} (lift : Location home α → Location σ α)
    (address : σ → Except Fault (Location home α)) (value : σ → Except Fault α) (s : σ) :
    Except Fault (Unit × σ) := do
  let loc := lift (← address s)
  return ((), loc.set (← value s) s)

/-- Both evaluators use the same expression, binding, array, and state semantics. -/
private abbrev evaluator (env : Cde.Dim.Env) (memory : Type)
    (runWhile : {τ : Type} → Exp τ .bool → Stm τ .unit → Stm τ .unit) : Cde where
  Exp scope := ExpWith env memory (scope.denoteWith (.ofEnv env memory))
  Stm scope := StmWith env memory (scope.denoteWith (.ofEnv env memory))
  num k {_} := evalNum env memory k
  sizeOps {_} := evalSizes env memory
  convert src dst x s := x s |> Functor.map (src.convert dst)
  mod {_ k} x y := fun s => do return intMod k (← x s) (← y s)
  math {_ k} _ op x y := fun s => do return op.eval k (← x s) (← y s)
  bitwise op x y := fun s => do return bitwise op (← x s) (← y s)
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
  borrow {_ _ _} path p := fun s => do return path.location (types := .ofEnv env memory) (← p s)
  load {_ _ _} path p := fun s => do return (path.location (types := .ofEnv env memory) (← p s)).get s
  store {_ _ _} path _ := writeThrough (path.location (types := .ofEnv env memory))
  fieldAddr p f := fun s => do return fieldLocation (types := .ofEnv env memory) f (← p s)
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
  newRef {_ _ _} _ _ _ initial body := fun s => do
    let v ← initial s
    let (result, (_, outer)) ← body (fun _ => .ok Cde.Location.fst) (v, s)
    return (result, outer)
  newStorage {_ _ _} _ _ _ initial body := fun s => do
    let v ← evalInitializer s initial
    let (result, (_, outer)) ← body (fun _ => .ok Cde.Location.fst) (v, s)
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
abbrev array (xs : Array t.denote) : backend.Exp Γ (.array (.fixed xs.size) t) :=
  fun _ => .ok xs.toVector

abbrev localOf (x : Location Γ.denote t.denote) : Cde.Local backend Γ t :=
  ⟨Γ, .here, fun _ => .ok x⟩

/-- A raw cursor checked against an input gives exactly Lean's ordinary optional lookup. -/
@[simp] theorem getAtIndex_const (xs : Array t.denote) (i : Nat) (s : Γ.denote) :
    backend.getAtIndex (σ := Γ) (array (t := t) xs) (fun _ => .ok i) s = readElement xs[i]? := by
  by_cases h : i < xs.size <;> simp [Cde.getAtIndex, array, Cde.Dim.eval, h, readElement] <;> rfl

@[simp] theorem getAtIndex_array (xs : Array t.denote) (idx : backend.Exp Γ .index) (s : Γ.denote) :
    backend.getAtIndex (σ := Γ) (array (t := t) xs) idx s = (do let i ← idx s; readElement xs[i]?) := by
  cases h : idx s with
  | error e => simp [Cde.getAtIndex, array, h]
  | ok i =>
    have eq := getAtIndex_const (Γ := Γ) (t := t) xs i s
    simpa [Cde.getAtIndex, array, h] using eq

@[simp] theorem weaken_array {τ : Cde.Ty} (xs : Array t.denote) :
    backend.weaken (τ := τ) (array (Γ := Γ) (t := t) xs) = array xs := rfl

@[simp] theorem index_apply (env : Cde.Dim.Env) (n : Nat) (fits : n < USize.size) (s : Γ.denoteIn env) :
    (backendWith env).index (σ := Γ) n fits s = .ok n := rfl

section
variable {env : Cde.Dim.Env}

@[simp] theorem cond_apply [Cde.ByValue t] (p : (backendWith env).Exp Γ .bool) (yes no : (backendWith env).Exp Γ t) (s : Γ.denoteIn env) :
    (backendWith env).cond p yes no s = (do if ← p s then yes s else no s) := rfl

@[simp] theorem check_apply [Cde.ByValue t] (p : (backendWith env).Exp Γ .bool) (x : (backendWith env).Exp Γ t) (s : Γ.denoteIn env) :
    (backendWith env).check p x s = (do if ← p s then x s else throw .outOfBounds) := rfl

@[simp] theorem indexDiv_apply (x y : (backendWith env).Exp Γ .index) (s : Γ.denoteIn env) :
    (backendWith env).indexDiv x y s = (do return (← x s) / (← y s)) := rfl

@[simp] theorem indexMod_apply (x y : (backendWith env).Exp Γ .index) (s : Γ.denoteIn env) :
    (backendWith env).indexMod x y s = (do return (← x s) % (← y s)) := rfl

@[simp] theorem indexLt_apply (x y : (backendWith env).Exp Γ .index) (s : Γ.denoteIn env) :
    (backendWith env).indexLt x y s = (do return decide ((← x s) < (← y s))) := rfl

@[simp] theorem indexEq_apply (x y : (backendWith env).Exp Γ .index) (s : Γ.denoteIn env) :
    (backendWith env).indexEq x y s = (do return (← x s) == (← y s)) := rfl

@[simp] theorem byteIndex_apply (x : (backendWith env).Exp Γ .u8) (s : Γ.denoteIn env) :
    (backendWith env).byteIndex x s = (do return (← x s).toNat) := rfl

@[simp] theorem indexMin_apply (x y : (backendWith env).Exp Γ .index) (s : Γ.denoteIn env) :
    (backendWith env).indexMin x y s = (do return min (← x s) (← y s)) := by
  cases hx : x s <;> cases hy : y s <;> simp [Cde.indexMin, hx, hy]
  rename_i a b
  by_cases h : a < b
  · simp [h, Nat.min_eq_left (Nat.le_of_lt h)]
  · simp [h, Nat.min_eq_right (Nat.le_of_not_gt h)]

@[simp] theorem indexNext_apply (i limit : (backendWith env).Exp Γ .index) (s : Γ.denoteIn env) :
    (backendWith env).indexNext i limit s = (do return min ((← i s) + 1) (← limit s)) := rfl

@[simp] theorem indexProductUpTo_apply (x y limit : (backendWith env).Exp Γ .index) (s : Γ.denoteIn env) :
    (backendWith env).indexProductUpTo x y limit s = (do return min ((← x s) * (← y s)) (← limit s)) := rfl

@[simp] theorem indexBound_apply (i bound : (backendWith env).Exp Γ .index) (s : Γ.denoteIn env) :
    (backendWith env).indexBound i bound s = (do
      let n ← i s
      if n < (← bound s) then return n else throw .outOfBounds) := by
  cases hi : i s <;> cases hb : bound s <;> simp [Cde.indexBound, hi, hb]

@[simp] theorem indexSpan_apply (start stop length : (backendWith env).Exp Γ .index) (s : Γ.denoteIn env) :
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

@[simp] theorem indexMulAdd_apply (a b c limit : (backendWith env).Exp Γ .index) (s : Γ.denoteIn env) :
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
variable {k : Cde.Scalar}

@[simp] theorem lit_apply (x : k.denote) (s : Γ.denote) : backend.lit (σ := Γ) (k := k) x s = .ok x := rfl

@[simp] theorem neg_apply (x : backend.Exp Γ (.scalar k)) (s : Γ.denote) :
    backend.neg (k := k) x s = (do return (scalarNum k).neg (← x s)) := rfl

@[simp] theorem add_apply (x y : backend.Exp Γ (.scalar k)) (s : Γ.denote) :
    backend.add (k := k) x y s = (do return (scalarNum k).add (← x s) (← y s)) := rfl

@[simp] theorem sub_apply (x y : backend.Exp Γ (.scalar k)) (s : Γ.denote) :
    backend.sub (k := k) x y s = (do return (scalarNum k).sub (← x s) (← y s)) := rfl

@[simp] theorem mul_apply (x y : backend.Exp Γ (.scalar k)) (s : Γ.denote) :
    backend.mul (k := k) x y s = (do return (scalarNum k).mul (← x s) (← y s)) := rfl

@[simp] theorem div_apply (x y : backend.Exp Γ (.scalar k)) (s : Γ.denote) :
    backend.div (k := k) x y s = (do return (scalarNum k).div (← x s) (← y s)) := rfl

theorem math_apply [Cde.IsFloat k] (op : Cde.MathOp)
    (x y : backend.Exp Γ (.scalar k)) (s : Γ.denote) :
    backend.math op x y s = (do return op.eval k (← x s) (← y s)) := rfl

theorem mod_apply {i : Cde.IntType} (x y : backend.Exp Γ (.scalar (.int i))) (s : Γ.denote) :
    backend.mod x y s = (do return intMod i (← x s) (← y s)) := rfl

theorem bitwise_apply {i : Cde.IntType} (op : Cde.BitOp i)
    (x y : backend.Exp Γ (.scalar (.int i))) (s : Γ.denote) :
    backend.bitwise op x y s = (do return bitwise op (← x s) (← y s)) := rfl

@[simp] theorem equal_apply (x y : backend.Exp Γ (.scalar k)) (s : Γ.denote) :
    backend.equal (k := k) x y s = (do return (scalarNum k).equal (← x s) (← y s)) := rfl

@[simp] theorem lt_apply (x y : backend.Exp Γ (.scalar k)) (s : Γ.denote) :
    backend.lt (k := k) x y s = (do return (scalarNum k).lt (← x s) (← y s)) := rfl

@[simp] theorem gt_apply (x y : backend.Exp Γ (.scalar k)) (s : Γ.denote) :
    backend.gt (k := k) x y s = (do return (scalarNum k).gt (← x s) (← y s)) := rfl

@[simp] theorem cast_apply {dst : Cde.Scalar} (x : backend.Exp Γ (.scalar k)) (s : Γ.denote) :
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

/-- Start with no local cells and the default caller store of type `Unit`. -/
def execute (program : backend.Stm .empty t) : Except Fault t.denote :=
  program () |> Functor.map Prod.fst

/-- Start with no local cells and the supplied dimensions and caller store. -/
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
    (body : backend.Exp Γ t → backend.Stm Γ .unit) (update : Γ.denote → t.denote → Γ.denote)
    (hbody : ∀ x s, body (fun _ => .ok x) s = .ok ((), update s x)) (s : Γ.denote) :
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

@[simp] theorem dref_localOf [Cde.ByValue t] (x : Location Γ.denote t.denote) (s : Γ.denote) :
    backend.dref (localOf (Γ := Γ) x) s = .ok (x.get s) := rfl

@[simp] theorem assign_localOf [Cde.ByValue t] (x : Location Γ.denote t.denote)
    (v : backend.Exp Γ t) (s : Γ.denote) :
    backend.assign (localOf (Γ := Γ) x) v s = (do let a ← v s; return ((), x.set a s)) := by rfl

/-- A successful accumulator body returns its final local value and outer state. -/
theorem withAccumulator_eq_ok [Cde.ByValue t] [Cde.Live Γ t] (initial : t.denote)
    (body : Cde.Local backend (.local t Γ) t → backend.Stm (.local t Γ) .unit)
    (s s' : Γ.denote) (result : t.denote)
    (hbody : body (localOf (Γ := .local t Γ) Cde.Location.fst)
      (initial, s) = .ok ((), (result, s'))) :
    backend.withAccumulator (t := t) (fun _ => .ok initial) body s = .ok (result, s') := by
  let loc : Location (t.denote × Γ.denote) t.denote := Cde.Location.fst
  change (do
    let out ← (do
      let step ← body (localOf (Γ := .local t Γ) loc) (initial, s)
      let v ← backend.dref (localOf (Γ := .local t Γ) loc) step.2
      return (v, step.2))
    pure (out.1, out.2.2)) = _
  rw [show body (localOf (Γ := .local t Γ) loc) (initial, s) = _ from hbody]
  simp [loc]

end LeanGen.Semantics
