import LeanGen.Semantics

/-! Synchronous operations indexed by their scalar inputs and Cde result.
An interpretation can return a scalar to a continuation or perform a unit action. -/

set_option autoImplicit false

namespace LeanGen.Effects

open Cde (Scalar Ty Region)

/-- Clients declare operations with their own arities, argument types and results. -/
abbrev Family := List Scalar → Ty → Type

/-- The same argument list shape carries expressions or their Lean values. -/
inductive Args (F : Scalar → Type) : List Scalar → Type where
  | nil : Args F []
  | cons {k ks} : F k → Args F ks → Args F (k :: ks)

abbrev Values := Args Scalar.denote
abbrev Operands (C : Cde) (σ : Region) := Args (fun k => C.Exp σ (.scalar k))

scoped syntax "args[" term,* "]" : term
macro_rules
  | `(args[]) => `(Args.nil)
  | `(args[$x]) => `(Args.cons $x Args.nil)
  | `(args[$x, $xs,*]) => `(Args.cons $x args[$xs,*])

/-- Only scalar and unit results cross the external call boundary. -/
abbrev output : Option Scalar → Ty
  | none => .unit
  | some k => .scalar k

/-- A completed operation with exactly the arguments and reply its type specifies. -/
structure Event (E : Family) where
  {params : List Scalar}
  {result : Option Scalar}
  op : E params (output result)
  args : Values params
  reply : (output result).denote

/-- A handler can consume input, record output and change the next reply. -/
abbrev Handler (E : Family) (S : Type) :=
  ∀ {ps t}, E ps t → Values ps → S → t.denote × S

/-- A kernel can bind a scalar result or sequence a unit action in the current region. -/
structure Perform (E : Family) (C : Cde) where
  /-- Bind the result once, even when the continuation reuses or ignores it. -/
  call : ∀ {σ t ps k}, E ps (.scalar k) → Operands C σ ps →
    (C.Exp σ (.scalar k) → C.Stm σ t) → C.Stm σ t
  /-- Execute a void call as a statement, without a result cell. -/
  emit : ∀ {σ ps}, E ps .unit → Operands C σ ps → C.Stm σ .unit

variable {E : Family} {S H α β γ : Type}

/-- The two handlers may represent state differently. Only a single operation
at a time is compared, on every related pair of states. -/
def HandlersAgree (src : Handler E S) (host : Handler E H) (rel : S → H → Prop) : Prop :=
  ∀ {ps t} (op : E ps t) args s h, rel s h →
    (src op args s).1 = (host op args h).1 ∧ rel (src op args s).2 (host op args h).2

theorem HandlersAgree.refl (src : Handler E S) : HandlersAgree src src Eq := by
  rintro _ _ op args s _ rfl
  exact ⟨rfl,rfl⟩

/-- A loop entry is a proof checkpoint. Only calls cross the host ABI. -/
inductive Observation (E : Family) where
  | call (event : Event E)
  | enter

/-- A finite observation. As in `Semantics.checkedWhile`, `.timeout` means
that a true guard needs another iteration. It is distinct from divergence. -/
structure Result (E : Family) (α : Type) where
  path : List (Observation E)
  out : Except Semantics.Fault α

namespace Result

/-- External events in program order, including those before a fault or timeout. -/
def events (r : Result E α) : List (Event E) :=
  r.path.filterMap fun
    | .call e => some e
    | .enter => none

def ticks : List (Observation E) → Nat
  | [] => 0
  | .call _ :: xs => ticks xs
  | .enter :: xs => ticks xs + 1

theorem ticks_append (xs ys : List (Observation E)) :
    ticks (xs ++ ys) = ticks xs + ticks ys := by
  induction xs with
  | nil => simp [ticks]
  | cons x xs ih => cases x <;> simp [ticks,ih] <;> omega

def lift (a : Except Semantics.Fault α) : Result E α := ⟨[], a⟩

def prepend (path : List (Observation E)) (a : Result E α) : Result E α :=
  ⟨path ++ a.path, a.out⟩

def bind (a : Result E α) (f : α → Result E β) : Result E β :=
  match a.out with
  | .error e => ⟨a.path, .error e⟩
  | .ok x => (f x).prepend a.path

end Result

/-- All nested and sequential while loops draw from one budget. The fuel
is internal to this interpreter. Neither user handlers nor C code see it. -/
structure Computation (E : Family) (α : Type) where
  run : Nat → Result E α

namespace Computation

def lift (a : Except Semantics.Fault α) : Computation E α := ⟨fun _ => Result.lift a⟩

def record (e : Event E) (a : Computation E α) : Computation E α :=
  ⟨fun fuel => (a.run fuel).prepend [.call e]⟩

instance : Monad (Computation E) where
  pure a := lift (.ok a)
  bind a f := ⟨fun fuel =>
    let r := a.run fuel
    r.bind fun x => (f x).run (fuel - Result.ticks r.path)⟩

end Computation

open Semantics

/-- The extra state belongs to the handler. Expressions can only inspect ordinary
Cde storage, so reading a bound result cannot run the effect again. -/
abbrev Stmt (E : Family) (S : Type) (env : Cde.Dim.Env) (σ : Cde.Region) (t : Cde.Ty) :=
  σ.denoteIn env × S → Computation E (t.denoteIn env × (σ.denoteIn env × S))

def liftStmt (p : α → Except Fault (β × α)) (s : α × S) : Computation E (β × (α × S)) :=
  Computation.lift ((p s.1).map fun x => (x.1, x.2, s.2))

private def localBody (x : Except Fault β)
    (body : (β × α) × S → Computation E (γ × (β × α) × S)) (s : α × S) :
    Computation E (γ × α × S) := do
  let v ← Computation.lift x
  let (r, (_, st), h) ← body ((v, s.1), s.2)
  return (r, st, h)

/-- Test the guard even on an empty budget. A false guard exits and a failed
guard propagates its fault. A true guard consumes exactly one unit on entry. -/
def runWhile (test : α → Except Fault Bool)
    (body : α × S → Computation E (Unit × α × S)) (fuel : Nat) (s : α × S) :
    Result E (Unit × α × S) :=
  match test s.1 with
  | .error e => Result.lift (.error e)
  | .ok false => Result.lift (.ok ((),s))
  | .ok true =>
    match fuel with
    | 0 => Result.lift (.error .timeout)
    | n + 1 =>
      let r := (body s).run n
      (r.bind fun x => runWhile test body (n - Result.ticks r.path) x.2).prepend [.enter]
termination_by fuel
decreasing_by exact Nat.lt_succ_of_le (Nat.sub_le ..)

abbrev evaluator (E : Family) (S : Type) (env : Cde.Dim.Env) : Cde :=
  { backendWith env with
    Stm := Stmt E S env
    unit := fun s => pure ((), s)
    store := fun p x => liftStmt ((backendWith env).store p x)
    ret := fun x => liftStmt ((backendWith env).ret x)
    seq := fun a b s => do
      let (_, t) ← a s
      b t
    if_ := fun p a b s => do
      if ← Computation.lift (p s.1) then a s else b s
    letL := fun x body s => do
      let v ← Computation.lift (x s.1)
      body (fun _ => .ok v) s
    newRef := fun x body s =>
      localBody (x s.1) (body (fun _ => .ok Cde.Location.fst)) s
    newStorage := fun x body s =>
      localBody (evalInitializer s.1 x) (body (fun _ => .ok Cde.Location.fst)) s
    for_ := fun lo hi body s => do
      let l ← Computation.lift (lo s.1)
      let h ← Computation.lift (hi s.1)
      loop (fun i => body (fun _ => .ok i)) l (h - l) s
    forFin := fun n body s =>
      loop (fun i t => if h : i < n.eval env then body (fun _ => .ok ⟨i,h⟩) t
        else Computation.lift (.error .outOfBounds)) 0 (n.eval env) s
    while_ := fun p a s => ⟨fun fuel => runWhile p a fuel s⟩ }

/-- Evaluate left to right. A failed argument suppresses the call. -/
def evalArgs {env : Cde.Dim.Env} {σ : Region} (st : σ.denoteIn env) :
    {ps : List Scalar} → Operands (Semantics.backendWith env) σ ps → Except Fault (Values ps)
  | _, .nil => .ok .nil
  | _, .cons a rest => do return .cons (← a st) (← evalArgs st rest)

def perform (env : Cde.Dim.Env) (src : Handler E S) : Perform E (evaluator E S env) where
  call {σ _ _ k} op xs use s := do
    let args ← Computation.lift (evalArgs (σ := σ) (env := env) s.1 xs)
    let (reply, next) := src op args s.2
    let r := use (fun _ => .ok reply) (s.1, next)
    r.record (Event.mk (result := some k) op args reply)
  emit {σ _} op xs s := do
    let args ← Computation.lift (evalArgs (σ := σ) (env := env) s.1 xs)
    let (reply, next) := src op args s.2
    Computation.record (Event.mk (result := none) op args reply) (pure ((),s.1,next))

end LeanGen.Effects
