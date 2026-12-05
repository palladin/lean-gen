import LeanGen.Cde.Ty

/-! A small implemented fragment of the Strymonas Cde interface.

Names follow upstream concepts using Lean casing. The backlog for guarded loops,
mutable array arguments, procedures, and PkCde is tracked in docs/PORTING.md.
UInt32 and Nat indexing are prototype extensions to upstream's signed `int`.

`σ` describes the local state available at a program point. Introducing a local of object type `t`
extends the state to `t.denoteIn C.sizes × σ`. Arrays, bounded indices and scoped
pointers are object types. A scalar write requires a pointer to live storage.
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
  Stm : Type → Cde.Ty → Type
  /-- Interpretation of procedure size parameters in the Lean types of local states. -/
  sizes : Cde.Dim.Env := fun _ => 0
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
  /-- Check a dynamic index against an exclusive extent. -/
  indexBound : {σ : Type} → Exp σ .index → Exp σ .index → Exp σ .index
  /-- Length of the half-open interval [start, stop) within a buffer of the supplied extent. -/
  indexSpan : {σ : Type} → Exp σ .index → Exp σ .index → Exp σ .index → Exp σ .index
  /-- Compute `a * b + c` if it is at most the supplied inclusive limit. -/
  indexMulAdd : {σ : Type} → Exp σ .index → Exp σ .index → Exp σ .index → Exp σ .index → Exp σ .index
  /-- Read the length of a dimension as an object-language index. -/
  dim : {σ : Type} → Cde.Dim → Exp σ .index
  fin : {σ : Type} → {n : Nat} → Fin n → Exp σ (.fin (.fixed n))
  checkFin : {σ : Type} → (n : Cde.Dim) → Exp σ .index → Exp σ (.fin n)
  forFin : {σ : Type} → (n : Cde.Dim) → (Exp σ (.fin n) → Stm σ .unit) → Stm σ .unit
  arrayGet' : {σ : Type} → {n : Cde.Dim} → {t : Cde.Ty} →
    Exp σ (.array n t) → Exp σ (.fin n) → Exp σ t
  /-- Shorten a pointer's lifetime to the current scope. -/
  borrow : {σ : Type} → {t : Cde.Ty} → {r : Cde.Region} → [Cde.Suffix (r.denoteIn sizes) σ] →
    [here : Cde.RegionOf sizes σ] → Exp σ (.ptr t r) → Exp σ (.ptr t here.region)
  /-- Read through a live pointer. An array lvalue can be subscripted in place. -/
  load : {σ : Type} → {t : Cde.Ty} → {r : Cde.Region} → [Cde.Suffix (r.denoteIn sizes) σ] →
    Exp σ (.ptr t r) → Exp σ t
  store : {σ : Type} → {t : Cde.Ty} → {r : Cde.Region} → [Cde.Suffix (r.denoteIn sizes) σ] →
    [Cde.ByValue t] → Exp σ (.ptr t r) → Exp σ t → Stm σ .unit
  elementAddr : {σ : Type} → {t : Cde.Ty} → {r : Cde.Region} → {n : Cde.Dim} →
    Exp σ (.ptr (.array n t) r) → Exp σ (.fin n) → Exp σ (.ptr t r)
  unit : {σ : Type} → Stm σ .unit
  seq : {σ : Type} → {t : Cde.Ty} → Stm σ .unit → Stm σ t → Stm σ t
  if_ : {σ : Type} → Exp σ .bool → Stm σ .unit → Stm σ .unit → Stm σ .unit
  letL : {σ : Type} → {t u : Cde.Ty} → [Cde.ByValue t] → Exp σ t → (Exp σ t → Stm σ u) → Stm σ u
  newRef : {σ : Type} → {t u : Cde.Ty} → [Cde.ByValue t] → [Cde.Live σ sizes t] → [Cde.Live σ sizes u] →
    [r : Cde.RegionOf sizes (t.denoteIn sizes × σ)] → Exp σ t →
    (Exp (t.denoteIn sizes × σ) (.ptr t r.region) → Stm (t.denoteIn sizes × σ) u) → Stm σ u
  /-- The initialized inline array lives in the body of this binder. -/
  newArray : {σ : Type} → {t u : Cde.Ty} → {n : Nat} → [NeZero n] →
    [Cde.Live σ sizes t] → [Cde.Live σ sizes u] → [r : Cde.RegionOf sizes (Vector (t.denoteIn sizes) n × σ)] →
    Cde.TBase t → Cde.Initializer (Exp σ) (.array (.fixed n) t) →
    (Exp (Vector (t.denoteIn sizes) n × σ) (.ptr (.array (.fixed n) t) r.region) →
      Stm (Vector (t.denoteIn sizes) n × σ) u) → Stm σ u
  weaken : {σ τ : Type} → {t : Cde.Ty} → Exp σ t → Exp (τ × σ) t
  for_ : {σ : Type} → Exp σ .index → Exp σ .index →
    (Exp σ .index → Stm σ .unit) → Stm σ .unit
  /-- Reevaluate the condition before each iteration, including the first. -/
  while_ : {σ : Type} → Exp σ .bool → Stm σ .unit → Stm σ .unit
  ret : {σ : Type} → {t : Cde.Ty} → [Cde.ByValue t] → Exp σ t → Stm σ t

namespace Cde

variable {σ : Type} {t u : Ty}

/-- A named mutable binder in kernel notation carries its pointer and scope evidence. -/
structure Local (C : Cde) (σ : Type) (t : Ty) where
  home : Region
  path : Suffix (home.denoteIn C.sizes) σ
  pointer : C.Exp σ (.ptr t home)

abbrev dref (C : Cde) [ByValue t] (x : Local C σ t) : C.Exp σ t :=
  @C.load σ t x.home x.path x.pointer

abbrev assign (C : Cde) [ByValue t] (x : Local C σ t) (v : C.Exp σ t) : C.Stm σ .unit :=
  @C.store σ t x.home x.path _ x.pointer v

abbrev addr (C : Cde) [r : RegionOf C.sizes σ] (x : Local C σ t) : C.Exp σ (.ptr t r.region) :=
  @C.borrow σ t x.home x.path r x.pointer

abbrev weakenLocal (C : Cde) {τ : Type} (x : Local C σ t) : Local C (τ × σ) t :=
  ⟨x.home, .under x.path, C.weaken x.pointer⟩

abbrev withLocal (C : Cde) [ByValue t] [Live σ C.sizes t] [Live σ C.sizes u]
    [r : RegionOf C.sizes (t.denoteIn C.sizes × σ)] (initial : C.Exp σ t)
    (body : Local C (t.denoteIn C.sizes × σ) t → C.Stm (t.denoteIn C.sizes × σ) u) : C.Stm σ u :=
  C.newRef initial fun p => body ⟨r.region, r.denotes.symm ▸ .here, p⟩

def arrayLen (C : Cde) {n} (_ : C.Exp σ (.array n t)) : C.Exp σ .index := C.dim n

/-- Use a computed cursor after checking it against this array's dimension. -/
def getAtIndex (C : Cde) {n} (xs : C.Exp σ (.array n t)) (i : C.Exp σ .index) : C.Exp σ t :=
  C.arrayGet' xs (C.checkFin n i)

/-- A word-returning kernel over two independently sized arguments. -/
abbrev PairKernel (t : Ty) := (C : Cde) → {n m : Dim} →
  C.Exp Unit (.array n t) → C.Exp Unit (.array m t) → C.Stm Unit .u32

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

/-- Like upstream array_get, bind an element load before continuing. -/
def arrayGet (C : Cde) {n} [ByValue t] (xs : C.Exp σ (.array n t)) (i : C.Exp σ (.fin n))
    (body : C.Exp σ t → C.Stm σ u) : C.Stm σ u :=
  C.letL (C.arrayGet' xs i) body

/-- The loop supplies a bounded index at each iteration, including for symbolic extents. -/
def forArray (C : Cde) {n} [ByValue t] (xs : C.Exp σ (.array n t))
    (body : C.Exp σ t → C.Stm σ .unit) : C.Stm σ .unit :=
  C.forFin n fun i => C.arrayGet xs i body

/-- Add to a mutable variable, evaluating both operands before the assignment. -/
def addAssign (C : Cde) {k : Scalar} (target : Local C σ (.scalar k))
    (value : C.Exp σ (.scalar k)) : C.Stm σ .unit :=
  target
    |> C.dref
    |> (C.add · value)
    |> C.assign target

/-- Initialize a local accumulator, execute its body, and return its final value. -/
def withAccumulator (C : Cde) [ByValue t] [Live σ C.sizes t] [RegionOf C.sizes (t.denoteIn C.sizes × σ)] (initial : C.Exp σ t)
    (body : Local C (t.denoteIn C.sizes × σ) t → C.Stm (t.denoteIn C.sizes × σ) .unit) : C.Stm σ t :=
  C.withLocal initial fun sum => C.seq (body sum) (sum |> C.dref |> C.ret)

end Cde
end LeanGen
