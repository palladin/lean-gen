import LeanGen.Cde.Ty

/-! A small implemented fragment of the Strymonas Cde interface.

Names follow upstream concepts using Lean casing. The backlog for guarded loops,
mutable array arguments, procedures, and PkCde is tracked in docs/PORTING.md.
The Lean backend distinguishes size arithmetic from indices bounded by an array dimension.

`σ` describes the local state available at a program point. Introducing a local of object type `t`
extends the state to `t.denoteWith C.dimTypes × σ`. Arrays, bounded indices and scoped
pointers are object types. A scalar write requires a pointer to live storage.
-/
set_option autoImplicit false

namespace LeanGen

/-- Operations at one scalar width. Integer arithmetic wraps at that width.
Floating-point arithmetic rounds each result to the precision of `k`. -/
structure Cde.Num (Exp : Cde.Ty → Type) (k : Cde.Scalar) where
  /-- Embed a Lean value of the selected scalar type. -/
  lit : k.denote → Exp (.scalar k)
  /-- Arithmetic negation. -/
  neg : Exp (.scalar k) → Exp (.scalar k)
  /-- Sum of the two operands. -/
  add : Exp (.scalar k) → Exp (.scalar k) → Exp (.scalar k)
  /-- Subtract the second operand from the first. -/
  sub : Exp (.scalar k) → Exp (.scalar k) → Exp (.scalar k)
  /-- Product of the two operands. -/
  mul : Exp (.scalar k) → Exp (.scalar k) → Exp (.scalar k)
  /-- Integer division truncates toward zero and gives zero for a zero divisor.
  Floating-point division uses IEEE arithmetic. -/
  div : Exp (.scalar k) → Exp (.scalar k) → Exp (.scalar k)
  /-- Numeric equality. A floating-point NaN compares unequal to every value. -/
  equal : Exp (.scalar k) → Exp (.scalar k) → Exp .bool
  /-- Strict less-than in the scalar's signed, unsigned, or floating-point order. -/
  lt : Exp (.scalar k) → Exp (.scalar k) → Exp .bool
  /-- Strict greater-than, with the same truth value as reversing the operands of `lt`. -/
  gt (x y : Exp (.scalar k)) : Exp .bool := lt y x

/-- What to do when a size calculation exceeds its inclusive limit. -/
inductive Cde.SizeOverflow where
  | reject
  | clamp

/-- Natural-number arithmetic on lengths and cursors. Sums and products evaluate both
operands and the limit. Machine backends check the limit before performing the operation. -/
structure Cde.SizeOps (Exp : Cde.Ty → Type) where
  /-- Add within `limit`. On overflow, report a bounds fault or return the limit. -/
  add (x y limit : Exp .index) (overflow : Cde.SizeOverflow := .reject) : Exp .index
  /-- Return `stop - start`, reporting a bounds fault if the endpoints are reversed. -/
  distance (start stop : Exp .index) : Exp .index
  /-- Multiply within `limit`, with the same overflow choices as addition. -/
  mul (x y limit : Exp .index) (overflow : Cde.SizeOverflow := .reject) : Exp .index
  /-- Natural quotient with `x / 0 = 0`. -/
  div : Exp .index → Exp .index → Exp .index
  /-- Natural remainder with `x % 0 = x`. -/
  mod : Exp .index → Exp .index → Exp .index
  /-- Strict order on sizes. -/
  lt : Exp .index → Exp .index → Exp .bool
  /-- Equality of sizes. -/
  equal : Exp .index → Exp .index → Exp .bool
  /-- Widen an unsigned byte without changing its value. -/
  ofByte : Exp .u8 → Exp .index
  /-- Observe the low 64 bits of a runtime length or cursor as a scalar. -/
  toUInt64 : Exp .index → Exp .u64

/-- The operations that interpret a low-level kernel. A failed index check reports
`.outOfBounds` in the Lean semantics and aborts the generated C computation. -/
structure Cde where
  /-- An expression of object type `t` can read the local state `σ`. -/
  Exp : (σ : Type) → (t : Cde.Ty) → Type
  /-- A statement can update local state `σ` and produce a result of object type `t`. -/
  Stm : (σ : Type) → (t : Cde.Ty) → Type
  /-- Lean types used for local storage. Read runtime extents with `dim` or `arrayLen`. -/
  dimTypes : Cde.Dim.Types := .ofEnv (fun _ => 0)
  /-- Select a scalar's operations, usable at each local scope of the kernel. -/
  num : (k : Cde.Scalar) → ⦃σ : Type⦄ → Cde.Num (Exp σ) k
  /-- Select the size arithmetic in the current kernel scope. -/
  sizeOps : ⦃σ : Type⦄ → Cde.SizeOps (Exp σ)
  /-- Convert between scalar types with the rounding and range rules of `Cde.Scalar.convert`. -/
  convert : {σ : Type} → (src dst : Cde.Scalar) → Exp σ (.scalar src) → Exp σ (.scalar dst)
  /-- Unsigned 32-bit remainder by a nonzero literal chosen by the generator. -/
  modConst : {σ : Type} → Exp σ .u32 → (divisor : UInt32) →
    (nonzero : divisor ≠ 0 := by decide) → Exp σ .u32
  /-- Bitwise AND of two unsigned 32-bit words. -/
  logAnd : {σ : Type} → Exp σ .u32 → Exp σ .u32 → Exp σ .u32

  /-- Boolean conjunction. Evaluate the right operand only when the left is true. -/
  and : {σ : Type} → Exp σ .bool → Exp σ .bool → Exp σ .bool
  /-- Boolean disjunction. Evaluate the right operand only when the left is false. -/
  or : {σ : Type} → Exp σ .bool → Exp σ .bool → Exp σ .bool

  /-- Select a by-value result, evaluating only the chosen branch. -/
  cond : {σ : Type} → {t : Cde.Ty} → [Cde.ByValue t] → Exp σ .bool → Exp σ t → Exp σ t → Exp σ t
  /-- Evaluate the value when the condition holds, otherwise report a bounds fault. -/
  check : {σ : Type} → {t : Cde.Ty} → [Cde.ByValue t] → Exp σ .bool → Exp σ t → Exp σ t

  /-- Read a dimension as an index, either its fixed length or the procedure's size parameter. -/
  dim : {σ : Type} → Cde.Dim → Exp σ .index
  /-- Embed a generator-known index whose Lean `Fin n` value already proves the fixed bound. -/
  fin : {σ : Type} → {n : Nat} → Fin n → Exp σ (.fin (.fixed n))
  /-- Check the raw index against dimension `n` and give the result the object type `.fin n`. -/
  checkFin : {σ : Type} → (n : Cde.Dim) → Exp σ .index → Exp σ (.fin n)
  /-- Visit indices from zero up to the dimension's length, in order, with a bound at each step. -/
  forFin : {σ : Type} → (n : Cde.Dim) → (Exp σ (.fin n) → Stm σ .unit) → Stm σ .unit
  /-- Read an array element using an index of the same dimension. Each use evaluates the read. -/
  arrayGet' : {σ : Type} → {n : Cde.Dim} → {t : Cde.Ty} →
    Exp σ (.array n t) → Exp σ (.fin n) → Exp σ t
  /-- Shorten a pointer's lifetime to the current scope. -/
  borrow : {σ : Type} → {t : Cde.Ty} → {r : Cde.Region} → [Cde.Suffix (r.denoteWith dimTypes) σ] →
    [here : Cde.RegionOf dimTypes σ] → Exp σ (.ptr t r) → Exp σ (.ptr t here.region)
  /-- Read through a live pointer. An array lvalue can be subscripted in place. -/
  load : {σ : Type} → {t : Cde.Ty} → {r : Cde.Region} → [Cde.Suffix (r.denoteWith dimTypes) σ] →
    Exp σ (.ptr t r) → Exp σ t
  /-- Write a value through a live pointer. Aliases observe the write. -/
  store : {σ : Type} → {t : Cde.Ty} → {r : Cde.Region} → [Cde.Suffix (r.denoteWith dimTypes) σ] →
    [Cde.ByValue t] → Exp σ (.ptr t r) → Exp σ t → Stm σ .unit
  /-- Take the address of a bounded array element, preserving its storage region. -/
  elementAddr : {σ : Type} → {t : Cde.Ty} → {r : Cde.Region} → {n : Cde.Dim} →
    Exp σ (.ptr (.array n t) r) → Exp σ (.fin n) → Exp σ (.ptr t r)

  /-- The empty statement. -/
  unit : {σ : Type} → Stm σ .unit
  /-- Run the first statement, then run the second in its resulting state. -/
  seq : {σ : Type} → {t : Cde.Ty} → Stm σ .unit → Stm σ t → Stm σ t
  /-- Evaluate the condition and execute the selected statement branch. -/
  if_ : {σ : Type} → Exp σ .bool → Stm σ .unit → Stm σ .unit → Stm σ .unit
  /-- Evaluate an expression once on entry and bind that value throughout the body. -/
  letL : {σ : Type} → {t u : Cde.Ty} → [Cde.ByValue t] → Exp σ t → (Exp σ t → Stm σ u) → Stm σ u
  /-- Initialize a mutable local and pass its address to the body. Its storage lives for that body. -/
  newRef : {σ : Type} → {t u : Cde.Ty} → [Cde.ByValue t] → [Cde.Live σ dimTypes t] → [Cde.Live σ dimTypes u] →
    [r : Cde.RegionOf dimTypes (t.denoteWith dimTypes × σ)] → Exp σ t →
    (Exp (t.denoteWith dimTypes × σ) (.ptr t r.region) → Stm (t.denoteWith dimTypes × σ) u) → Stm σ u
  /-- Initialize a nonempty inline array and pass its address to the body.
  The initializer determines the element type and extent. The array lives for the body. -/
  newArray : {σ : Type} → {t u : Cde.Ty} → {n : Nat} → [NeZero n] →
    [Cde.Live σ dimTypes t] → [Cde.Live σ dimTypes u] → [r : Cde.RegionOf dimTypes (Vector (t.denoteWith dimTypes) n × σ)] →
    [Cde.IsBase t] → Cde.Initializer (Exp σ) (.array (.fixed n) t) →
    (Exp (Vector (t.denoteWith dimTypes) n × σ) (.ptr (.array (.fixed n) t) r.region) →
      Stm (Vector (t.denoteWith dimTypes) n × σ) u) → Stm σ u
  /-- Use an outer expression under one more local. In state `(local, outer)` it reads `outer`. -/
  weaken : {σ τ : Type} → {t : Cde.Ty} → Exp σ t → Exp (τ × σ) t
  /-- Evaluate both bounds on entry, then visit `lo ≤ i < hi` in increasing unit steps. -/
  for_ : {σ : Type} → (lo hi : Exp σ .index) →
    (Exp σ .index → Stm σ .unit) → Stm σ .unit
  /-- Reevaluate the condition before each iteration, including the first. -/
  while_ : {σ : Type} → Exp σ .bool → Stm σ .unit → Stm σ .unit
  /-- Evaluate the expression and use it as the statement's result. -/
  ret : {σ : Type} → {t : Cde.Ty} → [Cde.ByValue t] → Exp σ t → Stm σ t

namespace Cde

variable {σ : Type} {t u : Ty}

/-- Embed an index literal that fits the generator's `USize`. The C backend also checks the target. -/
abbrev index (C : Cde) {σ : Type} (n : Nat) (fits : n < USize.size := by
    first | assumption | exact Nat.lt_of_lt_of_le (by decide) USize.le_size) : C.Exp σ .index :=
  let value : Fin USize.size := ⟨n, fits⟩
  C.dim (.fixed value.val)

section
variable (C : Cde)

abbrev indexDiv (x y : C.Exp σ .index) := C.sizeOps.div x y
abbrev indexMod (x y : C.Exp σ .index) := C.sizeOps.mod x y
abbrev indexLt (x y : C.Exp σ .index) := C.sizeOps.lt x y
abbrev indexEq (x y : C.Exp σ .index) := C.sizeOps.equal x y
abbrev byteIndex (x : C.Exp σ .u8) := C.sizeOps.ofByte x

/-- The smaller of two sizes. -/
def indexMin (x y : C.Exp σ .index) : C.Exp σ .index :=
  C.cond (C.indexLt x y) x y

/-- Advance a cursor, clamping at the inclusive limit. -/
def indexNext (i limit : C.Exp σ .index) : C.Exp σ .index :=
  C.sizeOps.add i (C.index 1) limit .clamp

/-- The capped product of two sizes, including empty rows. -/
def indexProductUpTo (rows cols limit : C.Exp σ .index) : C.Exp σ .index :=
  C.sizeOps.mul rows cols limit .clamp

/-- A raw index with a strict runtime bound. Use `checkFin` to obtain a bounded array index. -/
def indexBound (i bound : C.Exp σ .index) : C.Exp σ .index :=
  C.check (C.indexLt i bound) i

/-- Width of a half-open interval after checking both endpoints. -/
def indexSpan (start stop length : C.Exp σ .index) : C.Exp σ .index :=
  let stopInBounds := C.or (C.indexLt stop length) (C.indexEq stop length)
  C.sizeOps.distance start (C.check stopInBounds stop)

/-- Compute a linear offset, checking the inclusive bound before each operation. -/
def indexMulAdd (a b c limit : C.Exp σ .index) : C.Exp σ .index :=
  let remaining := C.sizeOps.distance c limit
  C.sizeOps.add (C.sizeOps.mul a b remaining) c limit

end

/-- A named mutable binder in kernel notation carries its pointer and scope evidence. -/
structure Local (C : Cde) (σ : Type) (t : Ty) where
  home : Region
  path : Suffix (home.denoteWith C.dimTypes) σ
  pointer : C.Exp σ (.ptr t home)

abbrev dref (C : Cde) [ByValue t] (x : Local C σ t) : C.Exp σ t :=
  @C.load σ t x.home x.path x.pointer

abbrev assign (C : Cde) [ByValue t] (x : Local C σ t) (v : C.Exp σ t) : C.Stm σ .unit :=
  @C.store σ t x.home x.path _ x.pointer v

abbrev addr (C : Cde) [r : RegionOf C.dimTypes σ] (x : Local C σ t) : C.Exp σ (.ptr t r.region) :=
  @C.borrow σ t x.home x.path r x.pointer

abbrev weakenLocal (C : Cde) {τ : Type} (x : Local C σ t) : Local C (τ × σ) t :=
  ⟨x.home, .under x.path, C.weaken x.pointer⟩

abbrev withLocal (C : Cde) [ByValue t] [Live σ C.dimTypes t] [Live σ C.dimTypes u]
    [r : RegionOf C.dimTypes (t.denoteWith C.dimTypes × σ)] (initial : C.Exp σ t)
    (body : Local C (t.denoteWith C.dimTypes × σ) t → C.Stm (t.denoteWith C.dimTypes × σ) u) : C.Stm σ u :=
  C.newRef initial fun p => body ⟨r.region, r.denotes.symm ▸ .here, p⟩

def arrayLen (C : Cde) {n} (_ : C.Exp σ (.array n t)) : C.Exp σ .index := C.dim n

/-- Use a computed cursor after checking it against this array's dimension. -/
def getAtIndex (C : Cde) {n} (xs : C.Exp σ (.array n t)) (i : C.Exp σ .index) : C.Exp σ t :=
  C.arrayGet' xs (C.checkFin n i)

/-- A word-returning kernel over two independently sized arguments. -/
abbrev PairKernel (t : Ty) := (C : Cde) → {n m : Dim} →
  C.Exp (t.inputScope C.dimTypes) (.array n t) → C.Exp (t.inputScope C.dimTypes) (.array m t) →
    C.Stm (t.inputScope C.dimTypes) .u32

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
def withAccumulator (C : Cde) [ByValue t] [Live σ C.dimTypes t] [RegionOf C.dimTypes (t.denoteWith C.dimTypes × σ)] (initial : C.Exp σ t)
    (body : Local C (t.denoteWith C.dimTypes × σ) t → C.Stm (t.denoteWith C.dimTypes × σ) .unit) : C.Stm σ t :=
  C.withLocal initial fun sum => C.seq (body sum) (sum |> C.dref |> C.ret)

end Cde
end LeanGen
