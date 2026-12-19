import LeanGen.Semantics

/-! Synchronous effects. The operation type belongs to the client. A call exchanges
three words and one reply, using the same scalar ABI as the runtime helpers. -/

set_option autoImplicit false

namespace LeanGen.Effects

structure Args where
  x : UInt64
  y : UInt64
  z : UInt64
  deriving BEq, Repr

structure Event (E : Type) where
  op : E
  args : Args
  reply : UInt64
  deriving BEq, Repr

/-- A handler can consume input, record output and change the next reply. -/
abbrev Handler (E S : Type) := E → Args → S → UInt64 × S

/-- A result is bound once. In particular `use` can discard it or reuse it. -/
abbrev Perform (E : Type) (C : Cde) :=
  {σ : Cde.Region} → {t : Cde.Ty} → E →
    C.Exp σ .u64 → C.Exp σ .u64 → C.Exp σ .u64 → (C.Exp σ .u64 → C.Stm σ t) → C.Stm σ t

variable {E S H α β γ : Type}

/-- The two handlers may represent state differently. Only a single operation
at a time is compared, on every related pair of states. -/
def HandlersAgree (src : Handler E S) (host : Handler E H) (rel : S → H → Prop) : Prop :=
  ∀ op args s h, rel s h →
    (src op args s).1 = (host op args h).1 ∧ rel (src op args s).2 (host op args h).2

theorem HandlersAgree.refl (src : Handler E S) : HandlersAgree src src Eq := by
  rintro op args s _ rfl
  exact ⟨rfl,rfl⟩

/-- A loop entry is a proof checkpoint. Only calls cross the host ABI. -/
inductive Observation (E : Type) where
  | call (event : Event E)
  | enter
  deriving BEq, Repr

/-- A finite observation. As in `Semantics.checkedWhile`, `.timeout` means
that a true guard needs another iteration. It is distinct from divergence. -/
structure Result (E α : Type) where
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
structure Computation (E α : Type) where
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
abbrev Stmt (E S : Type) (env : Cde.Dim.Env) (σ : Cde.Region) (t : Cde.Ty) :=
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

abbrev evaluator (E S : Type) (env : Cde.Dim.Env) : Cde :=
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

def perform (env : Cde.Dim.Env) (src : Handler E S) : Perform E (evaluator E S env) :=
  fun op a b c use s => do
    let args ← Computation.lift (do return Args.mk (← a s.1) (← b s.1) (← c s.1))
    let (reply, next) := src op args s.2
    let r := use (fun _ => .ok reply) (s.1, next)
    r.record ⟨op, args, reply⟩

end LeanGen.Effects
