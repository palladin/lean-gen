import LeanGen.Cde.Ty

/-! A small implemented fragment of the Strymonas Cde interface.

Names follow upstream concepts using Lean casing. The backlog for guarded loops,
mutable array arguments, procedures, and PkCde is tracked in docs/PORTING.md.
The Lean backend distinguishes size arithmetic from indices bounded by an array dimension.

`σ` describes the local state available at a program point. Introducing a local of object type `t`
extends its lexical region to `.local t σ`. Records, arrays, bounded indices and scoped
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

/-- Boolean word operations preserve the operand width. Shifts use a full word.
The public shift helpers normalize narrower counts and choose the extension. -/
inductive Cde.BitOp : Cde.IntType → Type where
  | and {k} : BitOp k
  | or {k} : BitOp k
  | xor {k} : BitOp k
  | shl : BitOp .u64
  | shr : BitOp .u64
  | sar : BitOp .i64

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

/-- Writable storage together with the evidence that it is live in the current scope. -/
structure Cde.Place (E : Cde.Region → Cde.Ty → Type) (σ : Cde.Region) (t : Cde.Ty) where
  home : Cde.Region
  path : Cde.Suffix home σ
  pointer : E σ (.ptr t home)

/-- A binder gives access to its storage in the scope where it was introduced. -/
def Cde.Place.here {E : Cde.Region → Cde.Ty → Type} {σ : Cde.Region} {t : Cde.Ty}
    (p : E σ (.ptr t σ)) : Cde.Place E σ t := ⟨σ, .here, p⟩

/-- The operations that interpret a low-level kernel. A failed index check reports
`.outOfBounds` in the Lean semantics and aborts the native kernel. -/
structure Cde where
  /-- An expression of object type `t` can read the local state `σ`. -/
  Exp : (σ : Cde.Region) → (t : Cde.Ty) → Type
  /-- A statement can update local state `σ` and produce a result of object type `t`. -/
  Stm : (σ : Cde.Region) → (t : Cde.Ty) → Type
  /-- Select a scalar's operations, usable at each local scope of the kernel. -/
  num : (k : Cde.Scalar) → ⦃σ : Cde.Region⦄ → Cde.Num (Exp σ) k
  /-- Select the size arithmetic in the current kernel scope. -/
  sizeOps : ⦃σ : Cde.Region⦄ → Cde.SizeOps (Exp σ)
  /-- Convert between scalar types with the rounding and range rules of `Cde.Scalar.convert`. -/
  convert : {σ : Cde.Region} → (src dst : Cde.Scalar) → Exp σ (.scalar src) → Exp σ (.scalar dst)
  /-- Integer remainder truncates the quotient toward zero. At divisor zero it
  returns the dividend. Signed minimum modulo -1 is zero. -/
  mod : {σ : Cde.Region} → {k : Cde.IntType} →
    Exp σ (.scalar (.int k)) → Exp σ (.scalar (.int k)) → Exp σ (.scalar (.int k))
  /-- A typed floating-point math call. Unary functions use a zero second operand. -/
  math : {σ : Cde.Region} → {k : Cde.Scalar} → [Cde.IsFloat k] → Cde.MathOp →
    Exp σ (.scalar k) → Exp σ (.scalar k) → Exp σ (.scalar k)
  /-- Strict bitwise operations are only available on integers. -/
  bitwise : {σ : Cde.Region} → {k : Cde.IntType} → Cde.BitOp k →
    Exp σ (.scalar (.int k)) → Exp σ (.scalar (.int k)) → Exp σ (.scalar (.int k))

  /-- Boolean conjunction. Evaluate the right operand only when the left is true. -/
  and : {σ : Cde.Region} → Exp σ .bool → Exp σ .bool → Exp σ .bool
  /-- Boolean disjunction. Evaluate the right operand only when the left is false. -/
  or : {σ : Cde.Region} → Exp σ .bool → Exp σ .bool → Exp σ .bool

  /-- Select a by-value result, evaluating only the chosen branch. -/
  cond : {σ : Cde.Region} → {t : Cde.Ty} → [Cde.ByValue t] → Exp σ .bool → Exp σ t → Exp σ t → Exp σ t
  /-- Evaluate the value when the condition holds, otherwise report a bounds fault. -/
  check : {σ : Cde.Region} → {t : Cde.Ty} → [Cde.ByValue t] → Exp σ .bool → Exp σ t → Exp σ t

  /-- Read a dimension as an index, either its fixed length or the procedure's size parameter. -/
  dim : {σ : Cde.Region} → Cde.Dim → Exp σ .index
  /-- Embed a generator-known index whose Lean `Fin n` value already proves the fixed bound. -/
  fin : {σ : Cde.Region} → {n : Nat} → Fin n → Exp σ (.fin (.fixed n))
  /-- Check the raw index against dimension `n` and give the result the object type `.fin n`. -/
  checkFin : {σ : Cde.Region} → (n : Cde.Dim) → Exp σ .index → Exp σ (.fin n)
  /-- Visit indices from zero up to the dimension's length, in order, with a bound at each step. -/
  forFin : {σ : Cde.Region} → (n : Cde.Dim) → (Exp σ (.fin n) → Stm σ .unit) → Stm σ .unit
  /-- Read an array element using an index of the same dimension. Each use evaluates the read. -/
  arrayGet' : {σ : Cde.Region} → {n : Cde.Dim} → {t : Cde.Ty} →
    Exp σ (.array n t) → Exp σ (.fin n) → Exp σ t
  /-- Shorten a pointer's lifetime to the current scope. -/
  borrow : {σ : Cde.Region} → {t : Cde.Ty} → {r : Cde.Region} → [Cde.Suffix r σ] →
    Exp σ (.ptr t r) → Exp σ (.ptr t σ)
  /-- Read through a live pointer. An array lvalue can be subscripted in place. -/
  load : {σ : Cde.Region} → {t : Cde.Ty} → {r : Cde.Region} → [Cde.Suffix r σ] →
    Exp σ (.ptr t r) → Exp σ t
  /-- Write a value through a live pointer. Aliases observe the write. -/
  store : {σ : Cde.Region} → {t : Cde.Ty} → {r : Cde.Region} → [Cde.Suffix r σ] →
    [Cde.ByValue t] → Exp σ (.ptr t r) → Exp σ t → Stm σ .unit
  /-- Take the address of a bounded array element, preserving its storage region. -/
  elementAddr : {σ : Cde.Region} → {t : Cde.Ty} → {r : Cde.Region} → {n : Cde.Dim} →
    Exp σ (.ptr (.array n t) r) → Exp σ (.fin n) → Exp σ (.ptr t r)

  /-- Project a field without copying it or changing its home region. -/
  fieldAddr : {σ : Cde.Region} → {s t : Cde.Ty} → {r : Cde.Region} →
    Exp σ (.ptr s r) → Cde.Field s t → Exp σ (.ptr t r)

  /-- The empty statement. -/
  unit : {σ : Cde.Region} → Stm σ .unit
  /-- Run the first statement, then run the second in its resulting state. -/
  seq : {σ : Cde.Region} → {t : Cde.Ty} → Stm σ .unit → Stm σ t → Stm σ t
  /-- Evaluate the condition and execute the selected statement branch. -/
  if_ : {σ : Cde.Region} → Exp σ .bool → Stm σ .unit → Stm σ .unit → Stm σ .unit
  /-- Evaluate an expression once on entry and bind that value throughout the body. -/
  letL : {σ : Cde.Region} → {t u : Cde.Ty} → [Cde.ByValue t] → Exp σ t → (Exp σ t → Stm σ u) → Stm σ u
  /-- Initialize a mutable local and pass its address to the body. Its storage lives for that body. -/
  newRef : {σ : Cde.Region} → {t u : Cde.Ty} → [Cde.ByValue t] → [Cde.Live σ t] → [Cde.Live σ u] →
    Exp σ t →
    (Exp (.local t σ) (.ptr t (.local t σ)) → Stm (.local t σ) u) → Stm σ u
  /-- Allocate a local cell from an initializer tree. The entire tree is evaluated
  before the cell becomes accessible to the body. -/
  newStorage : {σ : Cde.Region} → {t u : Cde.Ty} → [Cde.IsBase t] →
    [Cde.Live σ t] → [Cde.Live σ u] → Cde.Initializer (Exp σ) t →
    (Exp (.local t σ) (.ptr t (.local t σ)) → Stm (.local t σ) u) → Stm σ u
  /-- Use an outer expression under one more local. In state `(local, outer)` it reads `outer`. -/
  weaken : {σ : Cde.Region} → {τ t : Cde.Ty} → Exp σ t → Exp (.local τ σ) t
  /-- Evaluate both bounds on entry, then visit `lo ≤ i < hi` in increasing unit steps. -/
  for_ : {σ : Cde.Region} → (lo hi : Exp σ .index) →
    (Exp σ .index → Stm σ .unit) → Stm σ .unit
  /-- Reevaluate the condition before each iteration, including the first. -/
  while_ : {σ : Cde.Region} → Exp σ .bool → Stm σ .unit → Stm σ .unit
  /-- Evaluate the expression and use it as the statement's result. -/
  ret : {σ : Cde.Region} → {t : Cde.Ty} → [Cde.ByValue t] → Exp σ t → Stm σ t

namespace Cde

variable {σ : Cde.Region} {t u : Ty}

/-- Embed an index literal that fits the generator's `USize`. The native backend also checks the target width. -/
abbrev index (C : Cde) {σ : Cde.Region} (n : Nat) (fits : n < USize.size := by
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

/-- A named mutable binder in kernel notation. -/
abbrev Local (C : Cde) := Place C.Exp

/-- Store through the address of a bounded array element. -/
def arraySet (C : Cde) {n : Dim} [ByValue t] (xs : C.Local σ (.array n t))
    (i : C.Exp σ (.fin n)) (x : C.Exp σ t) : C.Stm σ .unit :=
  @C.store σ t xs.home xs.path _ (C.elementAddr xs.pointer i) x

/-- Read the array in its current state for use with the ordinary array operations. -/
abbrev arrayView (C : Cde) {n : Dim} (xs : C.Local σ (.array n t)) : C.Exp σ (.array n t) :=
  @C.load _ _ _ xs.path xs.pointer

abbrev dref (C : Cde) [ByValue t] (x : Local C σ t) : C.Exp σ t :=
  @C.load σ t x.home x.path x.pointer

abbrev assign (C : Cde) [ByValue t] (x : Local C σ t) (v : C.Exp σ t) : C.Stm σ .unit :=
  @C.store σ t x.home x.path _ x.pointer v

abbrev addr (C : Cde) (x : Local C σ t) : C.Exp σ (.ptr t σ) :=
  @C.borrow σ t x.home x.path x.pointer

/-- A field shares the allocation and lifetime of its parent place. -/
abbrev field (C : Cde) (x : C.Local σ t) (f : Field t u) : C.Local σ u :=
  ⟨x.home, x.path, C.fieldAddr x.pointer f⟩

abbrev weakenLocal (C : Cde) {τ : Ty} (x : Local C σ t) : Local C (.local τ σ) t :=
  ⟨x.home, .under x.path, C.weaken x.pointer⟩

abbrev withLocal (C : Cde) [ByValue t] [Live σ t] [Live σ u] (initial : C.Exp σ t)
    (body : Local C (.local t σ) t → C.Stm (.local t σ) u) : C.Stm σ u :=
  C.newRef initial fun p => body ⟨.local t σ, .here, p⟩

/-- Initialize a nonempty inline array and bind its address for the duration of the body. -/
abbrev newArray (C : Cde) {n : Nat} [NeZero n] [Live σ t] [Live σ u] [IsBase t]
    (initial : Initializer (C.Exp σ) (.array (.fixed n) t))
    (body : let cell := Ty.array (.fixed n) t
            let inner := Region.local cell σ
            C.Exp inner (.ptr cell inner) → C.Stm inner u) : C.Stm σ u :=
  C.newStorage initial body

/-- Introduce an initialized local array and bind its writable handle. -/
def withArray (C : Cde) {n : Nat} [NeZero n] [Live σ t] [Live σ u] [IsBase t]
    (initial : Initializer (C.Exp σ) (.array (.fixed n) t))
    (body : C.Local (.local (.array (.fixed n) t) σ) (.array (.fixed n) t) →
      C.Stm (.local (.array (.fixed n) t) σ) u) : C.Stm σ u :=
  C.newArray initial fun p => body (.here p)

/-- Bind a record as a writable place in its own region. -/
abbrev withRecord (C : Cde) {name : String} {rest : Ty} [Live σ (.member name t rest)]
    [Live σ u] [IsBase (.member name t rest)]
    (initial : Initializer (C.Exp σ) (.member name t rest))
    (body : let cell := Ty.member name t rest
            let inner := Region.local cell σ
            C.Local inner cell → C.Stm inner u) : C.Stm σ u :=
  C.newStorage initial fun p => body (.here p)

def arrayLen (C : Cde) {n} (_ : C.Exp σ (.array n t)) : C.Exp σ .index := C.dim n

/-- Use a computed cursor after checking it against this array's dimension. -/
def getAtIndex (C : Cde) {n} (xs : C.Exp σ (.array n t)) (i : C.Exp σ .index) : C.Exp σ t :=
  C.arrayGet' xs (C.checkFin n i)

/-- A word-returning kernel over two independently sized arguments. -/
abbrev PairKernel (t : Ty) := (C : Cde) → {n m : Dim} →
  C.Exp .empty (.array n t) → C.Exp .empty (.array m t) → C.Stm .empty .u32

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

/-- The upstream signed integer literal has 32 bits. -/
abbrev int (C : Cde) (x : Int32) : C.Exp σ .i32 := C.lit x

abbrev u32 (C : Cde) (x : UInt32) : C.Exp σ .u32 := (C.num .u32).lit x

/-- Remainder with the original generator-side nonzero check. -/
def modConst (C : Cde) (x : C.Exp σ .u32) (divisor : UInt32)
    (nonzero : divisor ≠ 0 := by decide) : C.Exp σ .u32 :=
  let _ := nonzero
  C.mod x (C.u32 divisor)

/-- Convert between two numeric object types, inferring the source from the expression. -/
def cast (C : Cde) (dst : Scalar) {src : Scalar} (x : C.Exp σ (.scalar src)) :
    C.Exp σ (.scalar dst) :=
  C.convert src dst x

section
variable (C : Cde) {k : IntType}

/-- Bitwise intersection, with both operands evaluated. -/
def logAnd (x y : C.Exp σ (.scalar (.int k))) := C.bitwise .and x y

/-- Bitwise union, with both operands evaluated. -/
def logOr (x y : C.Exp σ (.scalar (.int k))) := C.bitwise .or x y

/-- Bitwise exclusive or. -/
def logXor (x y : C.Exp σ (.scalar (.int k))) := C.bitwise .xor x y

/-- Complement exactly the bits of the operand. -/
def logNot (x : C.Exp σ (.scalar (.int k))) := C.logXor x (C.lit (k.ofInt (-1)))

-- The 64-bit shift instructions mask their own counts. For narrower words,
-- take the count modulo the source width before extending either operand.
private def shiftCount (n : C.Exp σ (.scalar (.int k))) :=
  if k.width = 64 then n else C.logAnd n (C.lit (k.ofInt (k.width - 1 : Nat)))

/-- Shift left, discarding high bits. Counts are reduced modulo the operand width. -/
def shiftLeft (x n : C.Exp σ (.scalar (.int k))) : C.Exp σ (.scalar (.int k)) :=
  C.cast (.int k) (C.bitwise .shl (C.cast .u64 x) (C.cast .u64 (C.shiftCount n)))

/-- Shift right, replicating the sign bit for signed integers and inserting zeros
for unsigned integers. Counts are reduced modulo the operand width. -/
def shiftRight (x n : C.Exp σ (.scalar (.int k))) : C.Exp σ (.scalar (.int k)) :=
  if k.isSigned then
    C.cast (.int k) (C.bitwise .sar (C.cast .i64 x) (C.cast .i64 (C.shiftCount n)))
  else
    C.cast (.int k) (C.bitwise .shr (C.cast .u64 x) (C.cast .u64 (C.shiftCount n)))

end

section
variable (C : Cde) {k : Scalar}

/-- Embed a Lean Boolean as an object-language condition. -/
def bool (x : Bool) : C.Exp σ .bool := C.equal (C.u32 1) (C.u32 x.toUInt32)

/-- Negate a Boolean expression, evaluating it once. -/
def not (p : C.Exp σ .bool) : C.Exp σ .bool := C.cond p (C.bool false) (C.bool true)

/-- Ordered less-than-or-equal is false if either operand is NaN. -/
def le (x y : C.Exp σ (.scalar k)) := C.or (C.lt x y) (C.equal x y)
/-- Ordered greater-than-or-equal is false if either operand is NaN. -/
def ge (x y : C.Exp σ (.scalar k)) := C.or (C.gt x y) (C.equal x y)

/-- The zero value at the chosen numeric precision. -/
def tbaseZero (k : Scalar) : C.Exp σ (.scalar k) := C.lit (k.ofNat 0)

/-- Convert the upstream signed 32-bit integer to a chosen scalar type. -/
def ofInt (k : Scalar) (x : C.Exp σ .i32) := C.cast k x

/-- Truncate toward zero, saturating to Int32 and mapping NaN to zero. -/
def truncate [IsFloat k] (x : C.Exp σ (.scalar k)) := C.cast .i32 x

variable [IsFloat k]

/-- Floating-point remainder with the sign of the dividend. -/
def rem (x y : C.Exp σ (.scalar k)) := C.math .rem x y

/-- Sine of an angle in radians. -/
def sin (x : C.Exp σ (.scalar k)) := C.math .sin x (C.tbaseZero k)
/-- Cosine of an angle in radians. -/
def cos (x : C.Exp σ (.scalar k)) := C.math .cos x (C.tbaseZero k)
/-- Natural exponential, at the operand's precision. -/
def exp (x : C.Exp σ (.scalar k)) := C.math .exp x (C.tbaseZero k)
/-- Natural logarithm, at the operand's precision. -/
def log (x : C.Exp σ (.scalar k)) := C.math .log x (C.tbaseZero k)
/-- Principal arctangent in radians. -/
def atan (x : C.Exp σ (.scalar k)) := C.math .atan x (C.tbaseZero k)
/-- Angle of the vector (x, y) in radians. -/
def atan2 (y x : C.Exp σ (.scalar k)) := C.math .atan2 y x

end

/-- Types with a defined initial value for scratch storage. In particular there
is no implicit choice of a valid pointer or a bounded index. -/
class ZeroInit (t : Ty) where
  zero : (C : Cde) → {σ : Region} → Initializer (C.Exp σ) t

instance {k : Scalar} : ZeroInit (.scalar k) := ⟨fun C => .value (C.tbaseZero k)⟩
instance : ZeroInit .bool := ⟨fun C => .value (C.bool false)⟩
instance : ZeroInit .index := ⟨fun C => .value (C.index 0)⟩

/-- A scratch local needs only a type. Reading before the first assignment
returns zero (false for a Boolean) in every interpretation. -/
def newURef (C : Cde) (t : Ty) [ZeroInit t] [IsBase t] [Live σ t] [Live σ u]
    (body : C.Local (.local t σ) t → C.Stm (.local t σ) u) : C.Stm σ u :=
  C.newStorage (ZeroInit.zero C) fun p => body (.here p)

/-- A nonempty scratch array. Each cell starts at zero independently. -/
def newUArray (C : Cde) (t : Ty) (n : Nat) [NeZero n] [ZeroInit t]
    [IsBase t] [Live σ t] [Live σ u]
    (body : let cell := Ty.array (.fixed n) t
            let inner := Region.local cell σ
            C.Local inner cell → C.Stm inner u) : C.Stm σ u :=
  C.withArray (by
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ _ => exact .array fun _ => ZeroInit.zero C) body

/-- An immutable table of generator-known values. It has no writable place
or runtime address, and can be used in any lexical region. -/
structure StaticArray (k : Scalar) (n : Nat) where
  values : Vector k.denote n

/-- Select a literal by binary search. Constants reside in the generated
instructions, so there is no per-call allocation or copy of the table. -/
def StaticArray.select {k : Scalar} {n : Nat} (xs : StaticArray k n) (C : Cde)
    (i : C.Exp σ .index) (lo hi : Nat) : C.Exp σ (.scalar k) :=
  if lo + 1 < hi then
    let mid := (lo + hi) / 2
    C.cond (C.indexLt i (C.dim (.fixed mid)))
      (xs.select C i lo mid) (xs.select C i mid hi)
  else C.lit (xs.values.toArray[lo]?.getD (k.ofNat 0))
termination_by hi - lo
decreasing_by all_goals omega

/-- Use a dynamic index with the same bounds policy as an ordinary array. -/
def staticGet (C : Cde) {k : Scalar} {n : Nat} (xs : StaticArray k n) (i : C.Exp σ .index) :
    C.Exp σ (.scalar k) :=
  C.check (C.indexLt i (C.dim (.fixed n))) (xs.select C i 0 n)

/-- A statically bounded lookup embeds just the requested literal. -/
def staticAt (C : Cde) {k : Scalar} {n : Nat} (xs : StaticArray k n) (i : Fin n) :
    C.Exp σ (.scalar k) :=
  C.lit xs.values[i]

/-- Bind a read-only constant table. Empty tables have length zero and every
lookup fails the ordinary bounds check. -/
def newStaticArray (C : Cde) (k : Scalar) (values : Array k.denote)
    (body : StaticArray k values.size → C.Stm σ u) : C.Stm σ u :=
  body ⟨values.toVector⟩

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

section
variable (C : Cde) {k : IntType}

/-- Integer minimum. Use `letL` to share an expensive operand. -/
def imin (x y : C.Exp σ (.scalar (.int k))) := C.cond (C.lt x y) x y
/-- Integer maximum in the signed or unsigned order of the operands. -/
def imax (x y : C.Exp σ (.scalar (.int k))) := C.cond (C.lt x y) y x

/-- Increment a live integer cell with wrapping arithmetic. -/
def incr (x : C.Local σ (.scalar (.int k))) := C.addAssign x (C.lit (k.ofInt 1))

/-- Decrement a live integer cell with wrapping arithmetic. -/
def decr (x : C.Local σ (.scalar (.int k))) :=
  C.assign x (C.sub (C.dref x) (C.lit (k.ofInt 1)))

/-- Execute the statement only if its condition holds. -/
def if1 (p : C.Exp σ .bool) (body : C.Stm σ .unit) := C.if_ p body C.unit

/-- Sequence statements in list order. -/
def seqs (statements : List (C.Stm σ .unit)) : C.Stm σ .unit :=
  statements.foldr C.seq C.unit

/-- An ascending signed loop. Snapshot the bounds and step once, reject a
nonpositive step, and test the optional guard before each iteration. Stop on
overshoot even when the next mathematical index would overflow Int32. -/
def forInt (lo hi : C.Exp σ .i32)
    (body : C.Exp (.local .i32 σ) .i32 → C.Stm (.local .i32 σ) .unit)
    (guard : Option (C.Exp σ .bool) := none) (step : C.Exp σ .i32 := C.int 1) : C.Stm σ .unit :=
  C.letL lo fun start => C.letL hi fun stop => C.letL step fun stride =>
    C.withLocal (C.check (C.gt stride (C.int 0)) start) fun i =>
      let limit := C.weaken stop
      let delta := C.weaken stride
      let below := C.lt (C.dref i) limit
      let test := guard.elim below fun p => C.and below (C.weaken p)
      let overflow := C.gt (C.dref i) (C.sub (C.int Int32.maxValue) delta)
      C.while_ test (C.seq (body (C.dref i))
        (C.assign i (C.cond overflow limit (C.add (C.dref i) delta))))

/-- Retry while the guard holds until the body calls its continuation in tail
position. The continuation runs before exit, without another guard evaluation.
The extra region holds the private retry flag. -/
def cloop {α : Type} (finish : α → C.Stm (.local .bool σ) .unit)
    (guard : Option (C.Exp σ .bool))
    (body : (α → C.Stm (.local .bool σ) .unit) → C.Stm (.local .bool σ) .unit) :
    C.Stm σ .unit :=
  C.withLocal (C.bool true) fun again =>
    let test := guard.elim (C.dref again) fun p => C.and (C.dref again) (C.weaken p)
    C.while_ test (body fun value => C.seq (finish value) (C.assign again (C.bool false)))

end

/-- Initialize a local accumulator, execute its body, and return its final value. -/
def withAccumulator (C : Cde) [ByValue t] [Live σ t] (initial : C.Exp σ t)
    (body : Local C (.local t σ) t → C.Stm (.local t σ) .unit) : C.Stm σ t :=
  C.withLocal initial fun sum => C.seq (body sum) (sum |> C.dref |> C.ret)

end Cde
end LeanGen
