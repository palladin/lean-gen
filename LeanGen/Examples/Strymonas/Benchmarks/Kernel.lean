import LeanGen.Cde.Notation

/-! Low-level final kernels from `benchmarks/benchmark_c.ml`.
As in `sum_int_long`, the cast to Int64 follows the Int32 arithmetic for one term. -/

set_option autoImplicit false

namespace LeanGen.Examples.Strymonas.Benchmarks.Kernel

open scoped LeanGen.Cde

def sum (C : Cde) {n} (input : C.Exp .empty (.array n .i32)) : C.Stm .empty .i64 :=
  cde {
    let mut acc : .i64 := 0
    for x in input do
      acc += C.cast .i64 x
    return acc
  }

def sumOfSquares (C : Cde) {n} (input : C.Exp .empty (.array n .i32)) : C.Stm .empty .i64 :=
  cde {
    let mut sum : .i64 := 0
    for x in input do
      sum += C.cast .i64 (x * x)
    return sum
  }

def sumOfSquaresEven (C : Cde) {n} (input : C.Exp .empty (.array n .i32)) : C.Stm .empty .i64 :=
  cde {
    let mut sum : .i64 := 0
    for x in input do
      if C.cast .u32 x % 2 == 0 then
        sum += C.cast .i64 (x * x)
    return sum
  }

/-- State while reducing into the kernel's single result word. -/
abbrev Acc := Cde.Region.local .i64 .empty

/-- Nested loops visit the Cartesian product in row-major order. -/
def sumRows (C : Cde) {n m}
    (xs : C.Exp .empty (.array n .i32)) (ys : C.Exp .empty (.array m .i32))
    (value : C.Exp Acc .i32 → C.Exp Acc .i32 → C.Exp Acc .i32) : C.Stm .empty .i64 :=
  cde {
    let mut sum : .i64 := 0
    for x in xs do
      for y in ys do
        sum += C.cast .i64 (value x y)
    return sum
  }

def cart (C : Cde) {n m}
    (xs : C.Exp .empty (.array n .i32)) (ys : C.Exp .empty (.array m .i32)) : C.Stm .empty .i64 :=
  sumRows C xs ys (· * ·)

def flatMapAfterZipWith (C : Cde) {n m}
    (xs : C.Exp .empty (.array n .i32)) (ys : C.Exp .empty (.array m .i32)) : C.Stm .empty .i64 :=
  sumRows C xs ys fun x y => y + (x + x)

/-- Sum exactly the values at indices below the bound. -/
def sumIndices (C : Cde) (count : C.Exp Acc .index)
    (value : C.Exp Acc .index → C.Exp Acc .i32) : C.Stm .empty .i64 :=
  cde {
    let mut sum : .i64 := 0
    for i in [:count] do
      sum += C.cast .i64 (value i)
    return sum
  }

def dotProduct (C : Cde) {n m}
    (xs : C.Exp .empty (.array n .i32)) (ys : C.Exp .empty (.array m .i32)) : C.Stm .empty .i64 :=
  cde {
    let mut sum : .i64 := 0
    for i in [:C.indexMin (C.dim n) (C.dim m)] do
      sum += C.cast .i64 (C.getAtIndex xs i * C.getAtIndex ys i)
    return sum
  }

/-- Look up a pair in a virtual row-major matrix. No intermediate array is emitted. -/
def atPair (C : Cde) {n m}
    (xs : C.Exp .empty (.array n .i32)) (ys : C.Exp .empty (.array m .i32)) (i : C.Exp Acc .index)
    (combine : C.Exp Acc .i32 → C.Exp Acc .i32 → C.Exp Acc .i32) : C.Exp Acc .i32 :=
  let width := C.dim m
  combine (C.getAtIndex (C.weaken xs) (C.indexDiv i width)) (C.getAtIndex (C.weaken ys) (C.indexMod i width))

def zipWithAfterFlatMap (C : Cde) {n m}
    (xs : C.Exp .empty (.array n .i32)) (ys : C.Exp .empty (.array m .i32)) : C.Stm .empty .i64 :=
  let limit := C.dim n
  sumIndices C (C.indexProductUpTo limit (C.dim m) limit) fun i =>
    C.getAtIndex (C.weaken xs) i + atPair C xs ys i (fun x y => y + x)

def flatMapTakeUpTo (C : Cde) {n m} (limit : C.Exp Acc .index)
    (xs : C.Exp .empty (.array n .i32)) (ys : C.Exp .empty (.array m .i32)) : C.Stm .empty .i64 :=
  sumIndices C (C.indexProductUpTo (C.dim n) (C.dim m) limit) fun i =>
    atPair C xs ys i (· * ·)

def flatMapTake (C : Cde) {n m} :
    C.Exp .empty (.array n .i32) → C.Exp .empty (.array m .i32) → C.Stm .empty .i64 :=
  flatMapTakeUpTo C (C.index 20_000_000)

def zipFlatFlatUpTo (C : Cde) {n m} (limit : C.Exp Acc .index)
    (xs : C.Exp .empty (.array n .i32)) (ys : C.Exp .empty (.array m .i32)) : C.Stm .empty .i64 :=
  sumIndices C (C.indexProductUpTo (C.dim n) (C.dim m) limit) fun i =>
    atPair C xs ys i (· * ·) + atPair C ys xs i (· - ·)

def zipFlatFlat (C : Cde) {n m} :
    C.Exp .empty (.array n .i32) → C.Exp .empty (.array m .i32) → C.Stm .empty .i64 :=
  zipFlatFlatUpTo C (C.index 200_000_000)

def bothInBounds {σ : Cde.Region} (C : Cde) (n m : Cde.Dim) (i j : C.Local σ .index) :
    C.Exp σ .bool :=
  C.and (C.indexLt (C.dref i) (C.dim n)) (C.indexLt (C.dref j) (C.dim m))

def advance {σ : Cde.Region} (C : Cde) (bound : Cde.Dim) (i : C.Local σ .index) : C.Stm σ .unit :=
  cde { i := C.indexNext i (C.dim bound) }

/-- Bind two independent array indices, starting at zero. -/
def withIndices {σ : Cde.Region} {t : Cde.Ty} (C : Cde) [Cde.Live σ t]
    (body : C.Local (.local .index (.local .index σ)) .index → C.Local (.local .index (.local .index σ)) .index → C.Stm (.local .index (.local .index σ)) t) :
    C.Stm σ t :=
  haveI : Cde.Live (.local .index σ) t := Cde.Live.weaken
  cde {
    let mut i : .index := 0
    let mut j : .index := 0
    body i j
  }

/-- Use a previously allocated local inside a pair of index bindings. -/
abbrev underIndices {σ : Cde.Region} {t : Cde.Ty} (C : Cde) (x : C.Local σ t) : C.Local (.local .index (.local .index σ)) t :=
  C.weakenLocal (C.weakenLocal x)

/-- A rejected word advances only its own cursor. A matching pair advances both. -/
def filterLoop {σ : Cde.Region} (C : Cde) {n m}
    (xs : C.Exp σ (.array n .i32)) (ys : C.Exp σ (.array m .i32))
    (sum : C.Local σ .i64) (i j : C.Local σ .index) : C.Stm σ .unit :=
  cde {
    while bothInBounds C n m i j do
      let x := C.getAtIndex xs i
      if x > 7 then
        let y := C.getAtIndex ys j
        if y > 5 then
          sum += C.cast .i64 (x + y)
          advance C n i
          advance C m j
        else
          advance C m j
      else
        advance C n i
  }

def zipFilterFilter (C : Cde) {n m}
    (xs : C.Exp .empty (.array n .i32)) (ys : C.Exp .empty (.array m .i32)) : C.Stm .empty .i64 :=
  cde {
    let mut sum : .i64 := 0
    do
      let mut i : .index := 0
      let mut j : .index := 0
      filterLoop C xs ys sum i j
    return sum
  }

/-- Move past one decoded bit. Byte 255 ends after its last zero. -/
def advanceBit {σ : Cde.Region} (C : Cde) (bound : Cde.Dim)
    (i offset : C.Local σ .index) (byte : C.Exp σ .index) : C.Stm σ .unit :=
  let next := C.indexNext (C.dref offset) (C.index 255)
  let width := C.indexNext byte (C.index 255)
  cde {
    if next == width then
      advance C bound i
      offset := 0
    else
      offset := next
  }

/-- Count a true bit once even when both inputs have a terminating bit at this position. -/
def decodeStep {σ : Cde.Region} (C : Cde) {n m}
    (xs : C.Exp σ (.array n .i32)) (ys : C.Exp σ (.array m .i32))
    (sum : C.Local σ .i64) (i j leftOffset rightOffset : C.Local σ .index) : C.Stm σ .unit :=
  cde {
    let x := C.byteIndex (C.cast .u8 (C.getAtIndex xs i))
    let y := C.byteIndex (C.cast .u8 (C.getAtIndex ys j))
    if leftOffset == x || rightOffset == y then
      sum += 1
    advanceBit C n i leftOffset x
    advanceBit C m j rightOffset y
  }

def decodeLoop {σ : Cde.Region} (C : Cde) {n m}
    (xs : C.Exp σ (.array n .i32)) (ys : C.Exp σ (.array m .i32))
    (sum : C.Local σ .i64) (i j leftOffset rightOffset : C.Local σ .index) : C.Stm σ .unit :=
  cde {
    while bothInBounds C n m i j do
      decodeStep C xs ys sum i j leftOffset rightOffset
  }

/-- Each run length is a byte stored in an Int32 array, as in the upstream driver. -/
def decoding (C : Cde) {n m}
    (xs : C.Exp .empty (.array n .i32)) (ys : C.Exp .empty (.array m .i32)) : C.Stm .empty .i64 :=
  cde {
    let mut sum : .i64 := 0
    do
      let mut i : .index := 0
      let mut j : .index := 0
      let mut leftOffset : .index := 0
      let mut rightOffset : .index := 0
      decodeLoop C xs ys sum i j leftOffset rightOffset
    return sum
  }

end LeanGen.Examples.Strymonas.Benchmarks.Kernel
