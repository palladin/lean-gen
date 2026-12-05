/-! A small implemented fragment of the Strymonas Cde interface.

Names follow upstream concepts using Lean casing. This is not yet a complete
port: generic base types, rich control flow, mutable arrays, procedures,
and PkCde are tracked in docs/PORTING.md. UInt32 and Nat indexing remain explicit
prototype extensions, not replacements for upstream's signed `int`.

`σ` describes the local state available at a program point. Introducing a local
UInt32 extends it to `UInt32 × σ`. Expressions and mutable locations are separate
categories. Arrays are read-only views. Kernels use these capabilities directly.
-/
set_option autoImplicit false

namespace LeanGen

structure Cde where
  Exp : Type → Type → Type
  Mut : Type → Type → Type
  Arr : Type → Type
  Stm : Type → Type → Type
  u32 : {σ : Type} → UInt32 → Exp σ UInt32
  /-- Embed a natural number that fits the generating platform's `size_t`. -/
  index : {σ : Type} → (n : Nat) → (fits : n < USize.size := by
    first | assumption | exact Nat.lt_of_lt_of_le (by decide) USize.le_size) → Exp σ Nat
  add : {σ : Type} → Exp σ UInt32 → Exp σ UInt32 → Exp σ UInt32
  mul : {σ : Type} → Exp σ UInt32 → Exp σ UInt32 → Exp σ UInt32
  /-- Unsigned remainder by a nonzero literal, as used in the Strymonas filters. -/
  modConst : {σ : Type} → Exp σ UInt32 → (divisor : UInt32) →
    (nonzero : divisor ≠ 0 := by decide) → Exp σ UInt32
  /-- Unsigned comparison of two words. -/
  gt : {σ : Type} → Exp σ UInt32 → Exp σ UInt32 → Exp σ Bool
  logAnd : {σ : Type} → Exp σ UInt32 → Exp σ UInt32 → Exp σ UInt32
  equal : {σ : Type} → Exp σ UInt32 → Exp σ UInt32 → Exp σ Bool
  arrayLen : {σ : Type} → Arr UInt32 → Exp σ Nat
  arrayGet' : {σ : Type} → Arr UInt32 → Exp σ Nat → Exp σ UInt32
  dref : {σ : Type} → Mut σ UInt32 → Exp σ UInt32
  assign : {σ : Type} → Mut σ UInt32 → Exp σ UInt32 → Stm σ Unit
  unit : {σ : Type} → Stm σ Unit
  seq : {σ α : Type} → Stm σ Unit → Stm σ α → Stm σ α
  if_ : {σ : Type} → Exp σ Bool → Stm σ Unit → Stm σ Unit → Stm σ Unit
  letL : {σ α : Type} → Exp σ UInt32 → (Exp σ UInt32 → Stm σ α) → Stm σ α
  newRef : {σ α : Type} → Exp σ UInt32 →
    (Mut (UInt32 × σ) UInt32 → Stm (UInt32 × σ) α) → Stm σ α
  weaken : {σ α : Type} → Exp σ α → Exp (UInt32 × σ) α
  weakenMut : {σ : Type} → Mut σ UInt32 → Mut (UInt32 × σ) UInt32
  for_ : {σ : Type} → Exp σ Nat → Exp σ Nat →
    (Exp σ Nat → Stm σ Unit) → Stm σ Unit
  ret : {σ α : Type} → Exp σ α → Stm σ α

namespace Cde

variable {σ α : Type}

/-- Check a host-computed index before constructing the object expression. -/
def index? (C : Cde) (n : Nat) : Option (C.Exp σ Nat) :=
  if h : n < USize.size then some (C.index n h) else none

/-- Like upstream `array_get`: bind a load before continuing. `arrayGet'` is
the corresponding raw expression. The current fragment supports UInt32 arrays. -/
def arrayGet (C : Cde) (input : C.Arr UInt32) (i : C.Exp σ Nat)
    (body : C.Exp σ UInt32 → C.Stm σ α) : C.Stm σ α :=
  C.arrayGet' input i |> (C.letL · body)

/-- Traverse a read-only array with an indexed loop, binding each loaded value. -/
def forArray (C : Cde) (input : C.Arr UInt32)
    (body : C.Exp σ UInt32 → C.Stm σ Unit) : C.Stm σ Unit :=
  C.for_ (C.index 0) (C.arrayLen input) fun i => C.arrayGet input i body

/-- Add to a mutable variable, evaluating both operands before the assignment. -/
def addAssign (C : Cde) (target : C.Mut σ UInt32)
    (value : C.Exp σ UInt32) : C.Stm σ Unit :=
  target
    |> C.dref
    |> (C.add · value)
    |> C.assign target

/-- Initialize a local accumulator, execute its body, and return its final value. -/
def withAccumulator (C : Cde) (initial : C.Exp σ UInt32)
    (body : C.Mut (UInt32 × σ) UInt32 → C.Stm (UInt32 × σ) Unit) : C.Stm σ UInt32 :=
  C.newRef initial fun sum => C.seq (body sum) (sum |> C.dref |> C.ret)

end Cde
end LeanGen
