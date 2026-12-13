import LeanGen.Cde

/-! Complex binary32 expressions, built from ordinary scalar operations.
A mutable complex number uses the same typed record layout as two Float32 fields. -/

set_option autoImplicit false

namespace LeanGen.Cde

/-- The object type of a stored complex value. -/
abbrev Ty.c32 : Ty := .record [("real", .f32), ("imag", .f32)]

/-- A complex expression has two components in the same lexical scope. -/
structure C32 (C : Cde) (σ : Region) where
  real : C.Exp σ .f32
  imag : C.Exp σ .f32

variable {C : Cde} {σ : Region}

/-- Construct a complex expression from its Cartesian components. -/
def complex (C : Cde) (real imag : C.Exp σ .f32) : C.C32 σ := ⟨real, imag⟩

namespace C32

/-- Embed the two components at binary32 precision. -/
def lit (C : Cde) (re im : Float32) : C.C32 σ := C.complex (C.lit re) (C.lit im)

def neg (z : C.C32 σ) : C.C32 σ := C.complex (C.neg z.real) (C.neg z.imag)
def add (z w : C.C32 σ) : C.C32 σ := C.complex (C.add z.real w.real) (C.add z.imag w.imag)
def sub (z w : C.C32 σ) : C.C32 σ := C.complex (C.sub z.real w.real) (C.sub z.imag w.imag)

/-- Multiplication rounds each product and each sum at binary32 precision. -/
def mul (z w : C.C32 σ) : C.C32 σ :=
  C.complex (C.sub (C.mul z.real w.real) (C.mul z.imag w.imag))
    (C.add (C.mul z.real w.imag) (C.mul z.imag w.real))

/-- Compute z * conjugate(w) directly, preserving the real and imaginary
operation order of a quadrature demodulator. -/
def mulConj (z w : C.C32 σ) : C.C32 σ :=
  C.complex (C.add (C.mul z.real w.real) (C.mul z.imag w.imag))
    (C.sub (C.mul z.imag w.real) (C.mul z.real w.imag))

/-- Widen the products and quotient to binary64 so squaring a finite nonzero
binary32 divisor cannot overflow or underflow. Round each result back to
binary32. A zero divisor produces NaNs by IEEE division. -/
def div (z w : C.C32 σ) : C.C32 σ :=
  let a := C.cast .f64 z.real
  let b := C.cast .f64 z.imag
  let c := C.cast .f64 w.real
  let d := C.cast .f64 w.imag
  let den := C.add (C.mul c c) (C.mul d d)
  let quotient := fun x => C.cast .f32 (C.div x den)
  C.complex (quotient (C.add (C.mul a c) (C.mul b d)))
    (quotient (C.sub (C.mul b c) (C.mul a d)))

instance : Neg (C.C32 σ) := ⟨neg⟩
instance : Add (C.C32 σ) := ⟨add⟩
instance : Sub (C.C32 σ) := ⟨sub⟩
instance : Mul (C.C32 σ) := ⟨mul⟩
instance : Div (C.C32 σ) := ⟨div⟩

/-- Reflect across the real axis, including the sign of imaginary zero. -/
def conj (z : C.C32 σ) : C.C32 σ := C.complex z.real (C.neg z.imag)

/-- Squared Euclidean norm. -/
def norm2 (z : C.C32 σ) : C.Exp σ .f32 :=
  C.add (C.mul z.real z.real) (C.mul z.imag z.imag)

/-- Principal phase in radians. -/
def arg (z : C.C32 σ) : C.Exp σ .f32 := C.atan2 z.imag z.real

/-- Multiply both components by a real scalar. -/
def scale (z : C.C32 σ) (s : C.Exp σ .f32) : C.C32 σ :=
  C.complex (C.mul s z.real) (C.mul s z.imag)

/-- Equality compares components. Equal magnitudes do not imply equality. -/
def equal (z w : C.C32 σ) : C.Exp σ .bool :=
  C.and (C.equal z.real w.real) (C.equal z.imag w.imag)

/-- Strict comparisons order squared magnitudes in ascending order. -/
def lt (z w : C.C32 σ) : C.Exp σ .bool := C.lt z.norm2 w.norm2
def gt (z w : C.C32 σ) : C.Exp σ .bool := C.gt z.norm2 w.norm2

/-- Evaluate both components once, real first, before entering the body. -/
def letL {t : Ty} (z : C.C32 σ) (body : C.C32 σ → C.Stm σ t) : C.Stm σ t :=
  C.letL z.real fun re => C.letL z.imag fun im => body (C.complex re im)

/-- Use a complex value as a record initializer, including inside arrays. -/
def init (z : C.C32 σ) : Initializer (C.Exp σ) .c32 :=
  .cons (.value z.real) (.last (.value z.imag))

/-- Scratch complex cells and arrays start at (0, 0). -/
instance : ZeroInit .c32 := ⟨fun C => (lit C 0 0).init⟩

/-- Create one complex local in its own region. -/
def withLocal {t : Ty} [Live σ t] (z : C.C32 σ)
    (body : C.Local (.local .c32 σ) .c32 → C.Stm (.local .c32 σ) t) : C.Stm σ t :=
  C.withRecord z.init body

/-- Read the two fields of a live complex cell. -/
def read (p : C.Local σ .c32) : C.C32 σ :=
  C.complex (C.dref (C.field p .here)) (C.dref (C.field p (.there .here)))

/-- Snapshot the entire right side before writing either field. This also
covers assignments such as z := z * z + c where the operands alias z. -/
def assign (p : C.Local σ .c32) (z : C.C32 σ) : C.Stm σ .unit :=
  z.letL fun v =>
    C.seq (C.assign (C.field p .here) v.real) (C.assign (C.field p (.there .here)) v.imag)

end C32
end LeanGen.Cde
