import LeanGen.Cde.Ty

/-! A small implemented fragment of the Strymonas Cde interface.

Names follow upstream concepts using Lean casing. This is not yet a complete
port: guarded for-loops, mutable arrays, procedures,
and PkCde are tracked in docs/PORTING.md. UInt32 and Nat indexing remain explicit
prototype extensions, not replacements for upstream's signed `int`.

`σ` describes the local state available at a program point. Introducing a local of object type `t`
extends the state to `t.denote × σ`. Expressions and mutable locations are separate
categories. Arrays are read-only views. Kernels use these capabilities directly.
-/
set_option autoImplicit false

namespace LeanGen

/-- Literal, arithmetic, and comparison operations for one object scalar type. -/
structure Cde.Num (Exp : Cde.Ty → Type) (k : Cde.Scalar) where
  lit : k.denote → Exp (.scalar k)
  neg : Exp (.scalar k) → Exp (.scalar k)
  add : Exp (.scalar k) → Exp (.scalar k) → Exp (.scalar k)
  sub : Exp (.scalar k) → Exp (.scalar k) → Exp (.scalar k)
  mul : Exp (.scalar k) → Exp (.scalar k) → Exp (.scalar k)
  /-- Integer division truncates toward zero and gives zero for a zero divisor.
  Floating-point division uses IEEE arithmetic. -/
  div : Exp (.scalar k) → Exp (.scalar k) → Exp (.scalar k)
  equal : Exp (.scalar k) → Exp (.scalar k) → Exp .bool
  lt : Exp (.scalar k) → Exp (.scalar k) → Exp .bool
  gt (x y : Exp (.scalar k)) : Exp .bool := lt y x

structure Cde where
  Exp : Type → Cde.Ty → Type
  Mut : Type → Cde.Ty → Type
  Arr : Cde.Ty → Type
  Stm : Type → Cde.Ty → Type
  /-- Select a scalar's operations, usable at each local scope of the kernel. -/
  num : (k : Cde.Scalar) → ⦃σ : Type⦄ → Cde.Num (Exp σ) k
  convert : {σ : Type} → (src dst : Cde.Scalar) → Exp σ (.scalar src) → Exp σ (.scalar dst)
  /-- Embed a natural number that fits the generating platform's `size_t`. -/
  index : {σ : Type} → (n : Nat) → (fits : n < USize.size := by
    first | assumption | exact Nat.lt_of_lt_of_le (by decide) USize.le_size) → Exp σ .index
  /-- Unsigned remainder by a nonzero literal, as used in the Strymonas filters. -/
  modConst : {σ : Type} → Exp σ .u32 → (divisor : UInt32) →
    (nonzero : divisor ≠ 0 := by decide) → Exp σ .u32
  logAnd : {σ : Type} → Exp σ .u32 → Exp σ .u32 → Exp σ .u32
  indexMin : {σ : Type} → Exp σ .index → Exp σ .index → Exp σ .index
  /-- Return `min (rows * cols) limit` without overflowing the target index type. -/
  indexProductUpTo : {σ : Type} → Exp σ .index → Exp σ .index → Exp σ .index → Exp σ .index
  /-- Index quotient with the Lean Nat convention for a zero divisor. -/
  indexDiv : {σ : Type} → Exp σ .index → Exp σ .index → Exp σ .index
  /-- Index remainder with the Lean Nat convention for a zero divisor. -/
  indexMod : {σ : Type} → Exp σ .index → Exp σ .index → Exp σ .index
  indexLt : {σ : Type} → Exp σ .index → Exp σ .index → Exp σ .bool
  /-- Short-circuit conjunction and disjunction. -/
  and : {σ : Type} → Exp σ .bool → Exp σ .bool → Exp σ .bool
  or : {σ : Type} → Exp σ .bool → Exp σ .bool → Exp σ .bool
  indexEq : {σ : Type} → Exp σ .index → Exp σ .index → Exp σ .bool
  /-- Advance an index by one up to its exclusive end. -/
  indexNext : {σ : Type} → Exp σ .index → Exp σ .index → Exp σ .index
  byteIndex : {σ : Type} → Exp σ .u8 → Exp σ .index
  arrayLen : {σ : Type} → {t : Cde.Ty} → Arr t → Exp σ .index
  arrayGet' : {σ : Type} → {t : Cde.Ty} → Arr t → Exp σ .index → Exp σ t
  dref : {σ : Type} → {t : Cde.Ty} → Mut σ t → Exp σ t
  assign : {σ : Type} → {t : Cde.Ty} → Mut σ t → Exp σ t → Stm σ .unit
  unit : {σ : Type} → Stm σ .unit
  seq : {σ : Type} → {t : Cde.Ty} → Stm σ .unit → Stm σ t → Stm σ t
  if_ : {σ : Type} → Exp σ .bool → Stm σ .unit → Stm σ .unit → Stm σ .unit
  letL : {σ : Type} → {t u : Cde.Ty} → Exp σ t → (Exp σ t → Stm σ u) → Stm σ u
  newRef : {σ : Type} → {t u : Cde.Ty} → Exp σ t →
    (Mut (t.denote × σ) t → Stm (t.denote × σ) u) → Stm σ u
  weaken : {σ τ : Type} → {t : Cde.Ty} → Exp σ t → Exp (τ × σ) t
  weakenMut : {σ τ : Type} → {t : Cde.Ty} → Mut σ t → Mut (τ × σ) t
  for_ : {σ : Type} → Exp σ .index → Exp σ .index →
    (Exp σ .index → Stm σ .unit) → Stm σ .unit
  /-- Reevaluate the condition before each iteration, including the first. -/
  while_ : {σ : Type} → Exp σ .bool → Stm σ .unit → Stm σ .unit
  ret : {σ : Type} → {t : Cde.Ty} → Exp σ t → Stm σ t

namespace Cde

/-- A word-returning final kernel over two read-only arrays of the same element type. -/
abbrev PairKernel (t : Ty) := (C : Cde) → C.Arr t → C.Arr t → C.Stm Unit .u32

variable {σ : Type} {t u : Ty}

section
variable (C : Cde) {k : Scalar}

def lit (x : k.denote) : C.Exp σ (.scalar k) := (C.num k).lit x
def neg (x : C.Exp σ (.scalar k)) : C.Exp σ (.scalar k) := (C.num k).neg x
def add (x y : C.Exp σ (.scalar k)) : C.Exp σ (.scalar k) := (C.num k).add x y
def sub (x y : C.Exp σ (.scalar k)) : C.Exp σ (.scalar k) := (C.num k).sub x y
def mul (x y : C.Exp σ (.scalar k)) : C.Exp σ (.scalar k) := (C.num k).mul x y
def div (x y : C.Exp σ (.scalar k)) : C.Exp σ (.scalar k) := (C.num k).div x y
def equal (x y : C.Exp σ (.scalar k)) : C.Exp σ .bool := (C.num k).equal x y
def lt (x y : C.Exp σ (.scalar k)) : C.Exp σ .bool := (C.num k).lt x y
def gt (x y : C.Exp σ (.scalar k)) : C.Exp σ .bool := (C.num k).gt x y

end

abbrev u32 (C : Cde) (x : UInt32) : C.Exp σ .u32 := (C.num .u32).lit x

/-- Convert between two numeric object types, inferring the source from the expression. -/
def cast (C : Cde) (dst : Scalar) {src : Scalar} (x : C.Exp σ (.scalar src)) :
    C.Exp σ (.scalar dst) :=
  C.convert src dst x

/-- Check a host-computed index before constructing the object expression. -/
def index? (C : Cde) (n : Nat) : Option (C.Exp σ .index) :=
  if h : n < USize.size then some (C.index n h) else none

/-- Like upstream `array_get`: bind a load before continuing. -/
def arrayGet (C : Cde) (input : C.Arr t) (i : C.Exp σ .index)
    (body : C.Exp σ t → C.Stm σ u) : C.Stm σ u :=
  C.arrayGet' input i |> (C.letL · body)

/-- Traverse a read-only array with an indexed loop, binding each loaded value. -/
def forArray (C : Cde) (input : C.Arr t)
    (body : C.Exp σ t → C.Stm σ .unit) : C.Stm σ .unit :=
  C.for_ (C.index 0) (C.arrayLen input) fun i => C.arrayGet input i body

/-- Add to a mutable variable, evaluating both operands before the assignment. -/
def addAssign (C : Cde) {k : Scalar} (target : C.Mut σ (.scalar k))
    (value : C.Exp σ (.scalar k)) : C.Stm σ .unit :=
  target
    |> C.dref
    |> (C.add · value)
    |> C.assign target

/-- Initialize a local accumulator, execute its body, and return its final value. -/
def withAccumulator (C : Cde) (initial : C.Exp σ t)
    (body : C.Mut (t.denote × σ) t → C.Stm (t.denote × σ) .unit) : C.Stm σ t :=
  C.newRef initial fun sum => C.seq (body sum) (sum |> C.dref |> C.ret)

end Cde
end LeanGen
