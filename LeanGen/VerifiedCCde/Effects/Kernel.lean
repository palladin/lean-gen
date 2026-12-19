import LeanGen.Effects
import LeanGen.VerifiedCCde.Preservation.Arguments
import LeanGen.VerifiedCCde.Preservation.Execution

/-! Final kernels with a client-defined set of synchronous operations. Construction
evidence describes the operations used by both interpretations. It has no premise
about execution, the handler contract, or the compiled C program. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Effects
open LeanGen.Effects Preservation
open LeanCFrontend.Ast (Expr QualType FunType)
open Cde (Region Ty Dim ByValue IsBase Live)
open CdeTop.Operations (Derives)
open CdeTop (Param ProcArgs)

variable {E : Family} {S : Type}

/-- Each operation has its own import and cannot shadow a built-in runtime helper. -/
structure Signature (E : Family) where
  name : ∀ {ps t}, E ps t → String
  distinct : ∀ {ps t qs u} (a : E ps t) (b : E qs u),
    name a = name b → ps = qs ∧ t = u ∧ HEq a b
  fresh : ∀ {ps t} (op : E ps t) args, response (name op) args = none

def retType : Option Cde.Scalar → QualType
  | none => qual .void
  | some k => scalar k

/-- Import exactly the declared parameters. Signed values and floats use the same
unsigned bit representation as ordinary Cde procedure arguments. -/
def prototype (ps : List Cde.Scalar) (r : Option Cde.Scalar) : FunType :=
  .mk (retType r) (ps.map scalar) false true

def buildArgs {ρ : Region} : {ps : List Cde.Scalar} → Operands backend ρ ps → Build (List Expr)
  | _, .nil => pure []
  | _, .cons x rest => do return (← x.run) :: (← buildArgs rest)

/-- Bind each scalar reply once. Void calls need no temporary. -/
def lower (sig : Signature E) : Perform E backend where
  call {_ _ ps k} op xs use := ⟨do
    let es ← buildArgs xs
    let ty := prototype ps (some k)
    requireFunction (sig.name op) ty
    let r ← snapshot (callExpr (sig.name op) ty es.toArray)
    (use ⟨pure r⟩).run⟩
  emit {_ ps} op xs := ⟨do
    let es ← buildArgs xs
    let ty := prototype ps none
    requireFunction (sig.name op) ty
    VerifiedCCde.emit (.expr (callExpr (sig.name op) ty es.toArray))⟩

inductive ArgumentsBuilt {env : Dim.Env} (R : Relation env) (ρ : Region) :
    {ps : List Cde.Scalar} → Operands (Semantics.backendWith env) ρ ps →
      Operands backend ρ ps → Prop where
  | nil : ArgumentsBuilt R ρ .nil .nil
  | cons {k ks a b} {xs : Operands (Semantics.backendWith env) ρ ks}
      {ys : Operands backend ρ ks} :
      Derives R (.exp ρ (.scalar k)) a b → ArgumentsBuilt R ρ xs ys →
      ArgumentsBuilt R ρ (.cons a xs) (.cons b ys)

/-- Only derivations using these rules can inhabit a kernel. The core rule
embeds an ordinary proved Cde statement. The recursive rules may perform
requests inside branches, lexical scopes, counted loops and unbounded loops. -/
inductive Built (src : Handler E S) (sig : Signature E) {env : Dim.Env} :
    (R : Relation env) → {ρ : Region} → {t : Ty} →
      LeanGen.Effects.Stmt E S env ρ t → Stm ρ t → Prop where
  | core {R : Relation env} {ρ t a b} (d : Derives R (.stm ρ t) a b) :
      Built src sig R (liftStmt a) b
  | seq {R : Relation env} {ρ t} {a : LeanGen.Effects.Stmt E S env ρ .unit} {b : Stm ρ .unit}
      {c : LeanGen.Effects.Stmt E S env ρ t} {d : Stm ρ t} :
      Built src sig R a b → Built src sig R c d →
      Built src sig R ((evaluator E S env).seq a c) (backend.seq b d)
  | branch {R : Relation env} {ρ} {p a} {x y : LeanGen.Effects.Stmt E S env ρ .unit}
      {b c : Stm ρ .unit} :
      Derives R (.exp ρ .bool) p a → Built src sig R x b → Built src sig R y c →
      Built src sig R ((evaluator E S env).if_ p x y) (backend.if_ a b c)
  | letL {R : Relation env} {ρ t u} [ByValue t] {a b}
      {f : (evaluator E S env).Exp ρ t → LeanGen.Effects.Stmt E S env ρ u}
      {g : Exp ρ t → Stm ρ u} :
      Derives R (.exp ρ t) a b →
      (∀ {x y}, Built src sig (R.bind x y) (f x) (g y)) →
      Built src sig R ((evaluator E S env).letL a f) (backend.letL b g)
  | newRef {R : Relation env} {ρ t u} [ByValue t] [Live ρ t] [Live ρ u] {a b}
      {f : (evaluator E S env).Exp (.local t ρ) (.ptr t (.local t ρ)) →
        LeanGen.Effects.Stmt E S env (.local t ρ) u}
      {g : Exp (.local t ρ) (.ptr t (.local t ρ)) → Stm (.local t ρ) u} :
      Derives R (.exp ρ t) a b →
      (∀ {x y}, Built src sig (R.bind x y) (f x) (g y)) →
      Built src sig R ((evaluator E S env).newRef a f) (backend.newRef b g)
  | newStorage {R : Relation env} {ρ t u} [IsBase t] [Live ρ t] [Live ρ u] {a b}
      {f : (evaluator E S env).Exp (.local t ρ) (.ptr t (.local t ρ)) →
        LeanGen.Effects.Stmt E S env (.local t ρ) u}
      {g : Exp (.local t ρ) (.ptr t (.local t ρ)) → Stm (.local t ρ) u} :
      Derives R (.init ρ t) a b →
      (∀ {x y}, Built src sig (R.bind x y) (f x) (g y)) →
      Built src sig R ((evaluator E S env).newStorage a f) (backend.newStorage b g)
  | while_ {R : Relation env} {ρ} {p a} {x : LeanGen.Effects.Stmt E S env ρ .unit}
      {b : Stm ρ .unit} :
      Derives R (.exp ρ .bool) p a → Built src sig R x b →
      Built src sig R ((evaluator E S env).while_ p x) (backend.while_ a b)
  | for_ {R : Relation env} {ρ} {a b x y}
      {f : (evaluator E S env).Exp ρ .index → LeanGen.Effects.Stmt E S env ρ .unit}
      {g : Exp ρ .index → Stm ρ .unit} :
      Derives R (.exp ρ .index) a x → Derives R (.exp ρ .index) b y →
      (∀ {x y}, Built src sig (R.bind x y) (f x) (g y)) →
      Built src sig R ((evaluator E S env).for_ a b f) (backend.for_ x y g)
  | forFin {R : Relation env} {ρ n}
      {f : (evaluator E S env).Exp ρ (.fin n) → LeanGen.Effects.Stmt E S env ρ .unit}
      {g : Exp ρ (.fin n) → Stm ρ .unit} :
      (∀ {x y}, Built src sig (R.bind x y) (f x) (g y)) →
      Built src sig R ((evaluator E S env).forFin n f) (backend.forFin n g)
  | call {R : Relation env} {ρ t ps k} (op : E ps (.scalar k)) {xs ys}
      {f : (evaluator E S env).Exp ρ (.scalar k) → LeanGen.Effects.Stmt E S env ρ t}
      {g : Exp ρ (.scalar k) → Stm ρ t} :
      ArgumentsBuilt R ρ xs ys →
      (∀ {x y}, Built src sig (R.bind x y) (f x) (g y)) →
      Built src sig R ((perform env src).call op xs f) ((lower sig).call op ys g)
  | emit {R : Relation env} {ρ ps} (op : E ps .unit) {xs ys} :
      ArgumentsBuilt R ρ xs ys →
      Built src sig R ((perform env src).emit op xs) ((lower sig).emit op ys)

/-- Scalar and read-only array binders, in the same order as `CdeTop.ProcArgs`. -/
abbrev Body (C : Cde) (r : Cde.Scalar) : List Param → Type
  | [] => C.Stm .empty (.scalar r)
  | .base k :: ps => C.Exp .empty (.scalar k) → Body C r ps
  | .array k :: ps => {n : Dim} → C.Exp .empty (.array n (.scalar k)) → Body C r ps

variable {ps : List Param} {r : Cde.Scalar}

def Constructed (src : Handler E S) (sig : Signature E) (env : Dim.Env) (r : Cde.Scalar) :
    (ps : List Param) → Relation env → Body (evaluator E S env) r ps → Body backend r ps → Prop
  | [], R, f, g => Built src sig R f g
  | .base k :: ps, R, f, g => ∀ x y, Constructed src sig env r ps
      (R.bind (σ := .empty) (t := .scalar k) x y) (f x) (g y)
  | .array k :: ps, R, f, g => ∀ (n : Dim) x y, Constructed src sig env r ps
      (R.bind (σ := .empty) (t := .array n (.scalar k)) x y) (f (n := n) x) (g (n := n) y)

/-- A final program with evidence that the two interpretations use the same
Cde operations and requests. Use `effect_derivation` for direct kernels. -/
structure Kernel (E : Family) (ps : List Param) (r : Cde.Scalar) where
  build : (C : Cde) → Perform E C → Body C r ps
  construction : ∀ (S : Type) (src : Handler E S) (sig : Signature E) (env : Dim.Env),
    Constructed src sig env r ps (empty env)
      (build (evaluator E S env) (perform env src)) (build backend (lower sig))

/-- Synthesize the construction evidence from the final operations. -/
macro "effect_derivation" : tactic =>
  `(tactic| (
    repeat' first
      | rw [Constructed]
      | exact Built.core .unit
      | apply Built.call
      | apply Built.emit
      | exact ArgumentsBuilt.nil
      | apply ArgumentsBuilt.cons
      | apply Built.seq
      | apply Built.branch
      | apply Built.letL
      | apply Built.newRef
      | apply Built.newStorage
      | apply Built.while_
      | apply Built.for_
      | apply Built.forFin
      | (apply Built.core; cde_derivation)
      | cde_derivation
      | intro _
    done))

def bindArgs (r : Cde.Scalar) : (ps : List Param) → Body backend r ps → Procedure ps r none
  | [], code => target.procBody code
  | .base _ :: ps, f => target.argBase "" fun x => bindArgs r ps (f x)
  | .array _ :: ps, f => target.argArray .read "" fun x => bindArgs r ps (f x)

def function (name : String) (sig : Signature E) (p : Kernel E ps r) : VerifiedCCde.Function :=
  ⟨name,r,(bindArgs r ps (p.build backend (lower sig))).run⟩

/-- Compile a standalone kernel, leaving its requested operations as imports. -/
def compile (name : String) (sig : Signature E) (p : Kernel E ps r) : Except String Checked :=
  VerifiedCCde.compile #[function name sig p]

def supply (env : Dim.Env) (r : Cde.Scalar) : (ps : List Param) →
    Body (evaluator E S env) r ps → ProcArgs ps → Nat → LeanGen.Effects.Stmt E S env .empty (.scalar r)
  | [], a, _, _ => a
  | .base k :: ps, f, xs, slot =>
    let pair := ProcArgs.uncons (.base k) ps xs
    supply env r ps (f (fun _ => .ok pair.1)) pair.2 slot
  | .array k :: ps, f, xs, slot =>
    let pair := ProcArgs.uncons (.array k) ps xs
    if h : pair.1.size = env slot then
      supply env r ps (f (n := .param slot) (fun _ => .ok (pair.1.toVector.cast h))) pair.2 (slot + 1)
    else fun _ => Computation.lift (.error .outOfBounds)

/-- Supply actual arguments once, then observe the computation at any fuel bound. -/
def evaluate (src : Handler E S) (p : Kernel E ps r) (xs : ProcArgs ps) (initial : S) :
    Computation E (r.denote × S) := do
  let env := Native.dimensions ps xs
  let a := p.build (evaluator E S env) (perform env src)
  let (v,_,s) ← supply env r ps a xs 0 ((),initial)
  return (v,s)

/-- Fuel limits the total number of successful `while_` body entries. -/
def eval (src : Handler E S) (p : Kernel E ps r) (xs : ProcArgs ps) (initial : S) (fuel : Nat) :
    Result E (r.denote × S) :=
  (evaluate src p xs initial).run fuel

end LeanGen.VerifiedCCde.Effects
