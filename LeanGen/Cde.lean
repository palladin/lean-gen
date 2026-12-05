import LeanGen.Cde.Scalar

/-! A small implemented fragment of the Strymonas Cde interface.

Names follow upstream concepts using Lean casing. This is not yet a complete
port: guarded for-loops, mutable arrays, procedures,
and PkCde are tracked in docs/PORTING.md. UInt32 and Nat indexing remain explicit
prototype extensions, not replacements for upstream's signed `int`.

`σ` describes the local state available at a program point. Introducing a local of type `α`
extends it to `α × σ`. Expressions and mutable locations are separate
categories. Arrays are read-only views. Kernels use these capabilities directly.
-/
set_option autoImplicit false

namespace LeanGen

/-- Object scalar types. Array indices lower to C `size_t`. -/
inductive Cde.TBase : Type → Type
  | int (kind : Cde.IntType) : TBase kind.denote
  | f32 : TBase Float32
  | f64 : TBase Float
  | index : TBase Nat
  | bool : TBase Bool

def Cde.TBase.scalar {α : Type} : Cde.Scalar α → TBase α
  | .int k => .int k
  | .f32 => .f32
  | .f64 => .f64

@[match_pattern] abbrev Cde.TBase.word := int .u32
@[match_pattern] abbrev Cde.TBase.byte := int .u8

/-- Literal, arithmetic, and comparison operations for one object scalar type. -/
structure Cde.Num (Exp : Type → Type) (α : Type) where
  lit : α → Exp α
  neg : Exp α → Exp α
  add : Exp α → Exp α → Exp α
  sub : Exp α → Exp α → Exp α
  mul : Exp α → Exp α → Exp α
  /-- Integer division truncates toward zero and gives zero for a zero divisor.
  Floating-point division uses IEEE arithmetic. -/
  div : Exp α → Exp α → Exp α
  equal : Exp α → Exp α → Exp Bool
  lt : Exp α → Exp α → Exp Bool
  gt (x y : Exp α) : Exp Bool := lt y x

structure Cde where
  Exp : Type → Type → Type
  Mut : Type → Type → Type
  Arr : Type → Type
  Stm : Type → Type → Type
  /-- Select a scalar's operations, usable at each local scope of the kernel. -/
  num : {α : Type} → Cde.Scalar α → ⦃σ : Type⦄ → Cde.Num (Exp σ) α
  convert : {σ α β : Type} → Cde.Scalar α → Cde.Scalar β → Exp σ α → Exp σ β
  /-- Embed a natural number that fits the generating platform's `size_t`. -/
  index : {σ : Type} → (n : Nat) → (fits : n < USize.size := by
    first | assumption | exact Nat.lt_of_lt_of_le (by decide) USize.le_size) → Exp σ Nat
  /-- Unsigned remainder by a nonzero literal, as used in the Strymonas filters. -/
  modConst : {σ : Type} → Exp σ UInt32 → (divisor : UInt32) →
    (nonzero : divisor ≠ 0 := by decide) → Exp σ UInt32
  logAnd : {σ : Type} → Exp σ UInt32 → Exp σ UInt32 → Exp σ UInt32
  indexMin : {σ : Type} → Exp σ Nat → Exp σ Nat → Exp σ Nat
  /-- Return `min (rows * cols) limit` without overflowing the target index type. -/
  indexProductUpTo : {σ : Type} → Exp σ Nat → Exp σ Nat → Exp σ Nat → Exp σ Nat
  /-- Index quotient with the Lean Nat convention for a zero divisor. -/
  indexDiv : {σ : Type} → Exp σ Nat → Exp σ Nat → Exp σ Nat
  /-- Index remainder with the Lean Nat convention for a zero divisor. -/
  indexMod : {σ : Type} → Exp σ Nat → Exp σ Nat → Exp σ Nat
  indexLt : {σ : Type} → Exp σ Nat → Exp σ Nat → Exp σ Bool
  /-- Short-circuit conjunction and disjunction. -/
  and : {σ : Type} → Exp σ Bool → Exp σ Bool → Exp σ Bool
  or : {σ : Type} → Exp σ Bool → Exp σ Bool → Exp σ Bool
  indexEq : {σ : Type} → Exp σ Nat → Exp σ Nat → Exp σ Bool
  /-- Advance an index by one up to its exclusive end. -/
  indexNext : {σ : Type} → Exp σ Nat → Exp σ Nat → Exp σ Nat
  byteIndex : {σ : Type} → Exp σ UInt8 → Exp σ Nat
  arrayLen : {σ α : Type} → Arr α → Exp σ Nat
  arrayGet' : {σ α : Type} → Arr α → Exp σ Nat → Exp σ α
  dref : {σ α : Type} → Mut σ α → Exp σ α
  assign : {σ α : Type} → Mut σ α → Exp σ α → Stm σ Unit
  unit : {σ : Type} → Stm σ Unit
  seq : {σ α : Type} → Stm σ Unit → Stm σ α → Stm σ α
  if_ : {σ : Type} → Exp σ Bool → Stm σ Unit → Stm σ Unit → Stm σ Unit
  letL : {σ α β : Type} → Exp σ α → (Exp σ α → Stm σ β) → Stm σ β
  newRef : {σ α β : Type} → Exp σ α → (Mut (α × σ) α → Stm (α × σ) β) → Stm σ β
  weaken : {σ α τ : Type} → Exp σ α → Exp (τ × σ) α
  weakenMut : {σ α τ : Type} → Mut σ α → Mut (τ × σ) α
  for_ : {σ : Type} → Exp σ Nat → Exp σ Nat →
    (Exp σ Nat → Stm σ Unit) → Stm σ Unit
  /-- Reevaluate the condition before each iteration, including the first. -/
  while_ : {σ : Type} → Exp σ Bool → Stm σ Unit → Stm σ Unit
  ret : {σ α : Type} → Exp σ α → Stm σ α

namespace Cde

/-- A word-returning final kernel over two read-only arrays of the same element type. -/
abbrev PairKernel (α : Type) := (C : Cde) → C.Arr α → C.Arr α → C.Stm Unit UInt32

variable {σ α β : Type}

section
variable (C : Cde) [k : HasScalar α]

def lit (x : α) : C.Exp σ α := (C.num k.type).lit x
def neg (x : C.Exp σ α) : C.Exp σ α := (C.num k.type).neg x
def add (x y : C.Exp σ α) : C.Exp σ α := (C.num k.type).add x y
def sub (x y : C.Exp σ α) : C.Exp σ α := (C.num k.type).sub x y
def mul (x y : C.Exp σ α) : C.Exp σ α := (C.num k.type).mul x y
def div (x y : C.Exp σ α) : C.Exp σ α := (C.num k.type).div x y
def equal (x y : C.Exp σ α) : C.Exp σ Bool := (C.num k.type).equal x y
def lt (x y : C.Exp σ α) : C.Exp σ Bool := (C.num k.type).lt x y
def gt (x y : C.Exp σ α) : C.Exp σ Bool := (C.num k.type).gt x y

end

abbrev u32 (C : Cde) (x : UInt32) : C.Exp σ UInt32 := (C.num .u32).lit x

/-- Convert between two object scalar types, inferring the source from the expression. -/
def cast (C : Cde) (β : Type) [src : HasScalar α] [dst : HasScalar β] (x : C.Exp σ α) :
    C.Exp σ β :=
  C.convert src.type dst.type x

/-- Check a host-computed index before constructing the object expression. -/
def index? (C : Cde) (n : Nat) : Option (C.Exp σ Nat) :=
  if h : n < USize.size then some (C.index n h) else none

/-- Like upstream `array_get`: bind a load before continuing. -/
def arrayGet (C : Cde) (input : C.Arr α) (i : C.Exp σ Nat)
    (body : C.Exp σ α → C.Stm σ β) : C.Stm σ β :=
  C.arrayGet' input i |> (C.letL · body)

/-- Traverse a read-only array with an indexed loop, binding each loaded value. -/
def forArray (C : Cde) (input : C.Arr α)
    (body : C.Exp σ α → C.Stm σ Unit) : C.Stm σ Unit :=
  C.for_ (C.index 0) (C.arrayLen input) fun i => C.arrayGet input i body

/-- Add to a mutable variable, evaluating both operands before the assignment. -/
def addAssign (C : Cde) [HasScalar α] (target : C.Mut σ α) (value : C.Exp σ α) : C.Stm σ Unit :=
  target
    |> C.dref
    |> (C.add · value)
    |> C.assign target

/-- Initialize a local accumulator, execute its body, and return its final value. -/
def withAccumulator (C : Cde) (initial : C.Exp σ α)
    (body : C.Mut (α × σ) α → C.Stm (α × σ) Unit) : C.Stm σ α :=
  C.newRef initial fun sum => C.seq (body sum) (sum |> C.dref |> C.ret)

end Cde
end LeanGen
