import LeanGen.CdeEx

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
def loop {m : Type → Type} [Monad m] (body : Nat → σ → m (Unit × σ)) (start : Nat) :
    Nat → σ → m (Unit × σ)
  | 0 => fun s => pure ((), s)
  | count + 1 => fun s => do
      let (_, s') ← body start s
      loop body (start + 1) count s'

/-- Partial semantics for an object-language while loop. The equation also
supports total-correctness proofs with a decreasing measure. -/
def whileLoop (condition : Exp σ Bool) (body : Stm σ Unit) (s : σ) : Option (Unit × σ) := do
  if ← condition s then
    let (_, next) ← body s
    whileLoop condition body next
  else return ((), s)
partial_fixpoint

theorem whileLoop_step (condition : Exp σ Bool) (body : Stm σ Unit) (s next : σ)
    (hcond : condition s = some true) (hbody : body s = some ((), next)) :
    whileLoop condition body s = whileLoop condition body next := by
  rw [whileLoop.eq_1]
  simp [hcond, hbody]

theorem whileLoop_stop (condition : Exp σ Bool) (body : Stm σ Unit) (s : σ)
    (hcond : condition s = some false) : whileLoop condition body s = some ((), s) := by
  rw [whileLoop.eq_1]
  simp [hcond]

/-- Both evaluators use the same expression, binding, array, and state semantics. -/
private abbrev evaluator (m : Type → Type) [Monad m] (read : {β : Type} → Option β → m β)
    (runWhile : {τ : Type} → Exp τ Bool → (τ → m (Unit × τ)) → τ → m (Unit × τ)) : Cde where
  Exp := Exp
  Mut := Location
  Arr := Array
  Stm := fun σ α => σ → m (α × σ)
  u32 x := fun _ => some x
  index i _ := fun _ => some i
  add x y := fun s => do return (← x s) + (← y s)
  sub x y := fun s => do return (← x s) - (← y s)
  mul x y := fun s => do return (← x s) * (← y s)
  modConst x n _ := fun s => do return (← x s) % n
  gt x y := fun s => do return decide ((← x s) > (← y s))
  logAnd x y := fun s => do return (← x s) &&& (← y s)
  equal x y := fun s => do return (← x s) == (← y s)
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
  arrayLen xs := fun _ => some xs.size
  arrayGet' xs i := fun s => do xs[← i s]?
  dref loc := fun s => some (loc.get s)
  assign loc value := fun s => do return ((), loc.set (← read (value s)) s)
  unit := fun s => pure ((), s)
  seq first second := fun s => do
    let (_, s') ← first s
    second s'
  if_ condition yes no := fun s => do
    if ← read (condition s) then yes s else no s
  letL value body := fun s => do
    let v ← read (value s)
    body (fun _ => some v) s
  newRef initial body := fun s => do
    let v ← read (initial s)
    let (result, (_, outer)) ← body
      { get := Prod.fst, set := fun x state => (x, state.2) } (v, s)
    return (result, outer)
  weaken value := fun s => value s.2
  weakenMut loc :=
    { get := fun s => loc.get s.2
      set := fun x s => (s.1, loc.set x s.2) }
  for_ lower upper body := fun s => do
    let lo ← read (lower s)
    let hi ← read (upper s)
    loop (fun i => body (fun _ => some i)) lo (hi - lo) s
  while_ := runWhile
  ret value := fun s => do return (← read (value s), s)

/-- Unbounded interpretation observed by the equivalence theorems. A successful result
includes termination and valid reads. Use `checkedBackend` for diagnostic execution. -/
abbrev backend : Cde := evaluator Option id whileLoop

inductive Fault where
  | outOfBounds
  | timeout
  deriving BEq, Repr, DecidableEq

private def checkedRead {β : Type} : Option β → Except Fault β
  | some x => .ok x
  | none => .error .outOfBounds

private def checkedWhile (condition : Exp σ Bool) (body : σ → Except Fault (Unit × σ)) :
    Nat → σ → Except Fault (Unit × σ)
  | fuel, s => do
    if ← checkedRead (condition s) then
      match fuel with
      | 0 => throw .timeout
      | fuel + 1 =>
        let (_, next) ← body s
        checkedWhile condition body fuel next
    else return ((), s)

/-- Diagnostic interpretation. Each while-loop invocation may enter its body up to
`fuel` times. Bounds errors propagate through nested statements independently of timeout. -/
abbrev checkedBackend (fuel : Nat) : Cde :=
  evaluator (Except Fault) checkedRead (fun condition body => checkedWhile condition body fuel)

section
variable (m : Type → Type) [Monad m] (read : {β : Type} → Option β → m β)
  (runWhile : {τ : Type} → Exp τ Bool → (τ → m (Unit × τ)) → τ → m (Unit × τ))

private abbrev numeric {β : Type} [Neg β] [Add β] [Sub β] [Mul β] [BEq β] [LT β] [DecidableLT β] :
    CdeEx.Num (evaluator m read runWhile) β where
  lit x _ := some x
  neg x s := do return -(← x s)
  add x y s := do return (← x s) + (← y s)
  sub x y s := do return (← x s) - (← y s)
  mul x y s := do return (← x s) * (← y s)
  equal x y s := do return (← x s) == (← y s)
  lt x y s := do return decide ((← x s) < (← y s))

private abbrev numericExtension : CdeEx (evaluator m read runWhile) where
  num k := match k with
    | .int .u8 | .int .u16 | .int .u32 | .int .u64
    | .int .i8 | .int .i16 | .int .i32 | .int .i64
    | .f32 | .f64 => numeric m read runWhile
  quotient k := match k with
    | .int .u8 | .int .u16 | .int .u32 | .int .u64
    | .int .i8 | .int .i16 | .int .i32 | .int .i64
    | .f32 | .f64 => fun x y s => do return (← x s) / (← y s)
  convert src dst x s := (x s).map (src.convert dst)
end

/-- Interpret the final arithmetic operations using the corresponding Lean operations. -/
abbrev num {α : Type} [Neg α] [Add α] [Sub α] [Mul α] [BEq α] [LT α] [DecidableLT α] :
    CdeEx.Num backend α := numeric Option id whileLoop

instance : CdeEx backend := numericExtension Option id whileLoop
instance (fuel : Nat) : CdeEx (checkedBackend fuel) :=
  numericExtension (Except Fault) checkedRead (fun condition body => checkedWhile condition body fuel)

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
theorem forArray_eq_foldl (input : Array α)
    (body : backend.Exp σ α → Stm σ Unit) (update : σ → α → σ)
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
theorem withAccumulator_eq_some (initial : α)
    (body : backend.Mut (α × σ) α → Stm (α × σ) Unit)
    (s s' : σ) (result : α)
    (hbody : body { get := Prod.fst, set := fun value state => (value, state.2) }
      (initial, s) = some ((), (result, s'))) :
    backend.withAccumulator (fun _ => some initial) body s = some (result, s') := by
  simp [Cde.withAccumulator, hbody]

end LeanGen.Semantics
