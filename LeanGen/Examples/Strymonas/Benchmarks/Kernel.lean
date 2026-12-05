import LeanGen.Cde.Notation

/-! Low-level final kernels from `benchmarks/benchmark_abstract.ml`. -/

set_option autoImplicit false

namespace LeanGen.Examples.Strymonas.Benchmarks.Kernel

open scoped LeanGen.Cde

def sum (C : Cde) (input : C.Arr .u32) : C.Stm Unit .u32 :=
  cde {
    let mut acc : .u32 := 0
    for x in input do
      acc += x
    return acc
  }

def sumOfSquares {k : Cde.Scalar} (C : Cde) (input : C.Arr (.scalar k)) :
    C.Stm Unit (.scalar k) :=
  cde {
    let mut sum : .scalar k := 0
    for x in input do
      sum += x * x
    return sum
  }

def sumOfSquaresEven (C : Cde) (input : C.Arr .u32) : C.Stm Unit .u32 :=
  cde {
    let mut sum : .u32 := 0
    for x in input do
      if x % 2 == 0 then
        sum += x * x
    return sum
  }

/-- State while reducing into the kernel's single result word. -/
abbrev Acc := UInt32 × Unit

/-- Nested loops visit the Cartesian product in row-major order. -/
def sumRows (C : Cde) (xs ys : C.Arr .u32)
    (value : C.Exp Acc .u32 → C.Exp Acc .u32 → C.Exp Acc .u32) : C.Stm Unit .u32 :=
  cde {
    let mut sum : .u32 := 0
    for x in xs do
      for y in ys do
        sum += value x y
    return sum
  }

def cart (C : Cde) (xs ys : C.Arr .u32) : C.Stm Unit .u32 :=
  sumRows C xs ys (· * ·)

def flatMapAfterZipWith (C : Cde) (xs ys : C.Arr .u32) : C.Stm Unit .u32 :=
  sumRows C xs ys fun x y => y + (x + x)

/-- Sum exactly the values at indices below the bound. -/
def sumIndices (C : Cde) (count : C.Exp Acc .index)
    (value : C.Exp Acc .index → C.Exp Acc .u32) : C.Stm Unit .u32 :=
  cde {
    let mut sum : .u32 := 0
    for i in [:count] do
      sum += value i
    return sum
  }

def dotProduct (C : Cde) (xs ys : C.Arr .u32) : C.Stm Unit .u32 :=
  cde {
    let mut sum : .u32 := 0
    for i in [:C.indexMin (C.arrayLen xs) (C.arrayLen ys)] do
      sum += xs[i] * ys[i]
    return sum
  }

/-- Look up a pair in a virtual row-major matrix. No intermediate array is emitted. -/
def atPair (C : Cde) (xs ys : C.Arr .u32) (i : C.Exp Acc .index)
    (combine : C.Exp Acc .u32 → C.Exp Acc .u32 → C.Exp Acc .u32) : C.Exp Acc .u32 :=
  let width := C.arrayLen ys
  combine (C.arrayGet' xs (C.indexDiv i width)) (C.arrayGet' ys (C.indexMod i width))

def zipWithAfterFlatMap (C : Cde) (xs ys : C.Arr .u32) : C.Stm Unit .u32 :=
  let n := C.arrayLen xs
  sumIndices C (C.indexProductUpTo n (C.arrayLen ys) n) fun i =>
    C.arrayGet' xs i + atPair C xs ys i (fun x y => y + x)

def flatMapTakeUpTo (C : Cde) (limit : C.Exp Acc .index) (xs ys : C.Arr .u32) : C.Stm Unit .u32 :=
  sumIndices C (C.indexProductUpTo (C.arrayLen xs) (C.arrayLen ys) limit) fun i =>
    atPair C xs ys i (· * ·)

def flatMapTake (C : Cde) : C.Arr .u32 → C.Arr .u32 → C.Stm Unit .u32 :=
  flatMapTakeUpTo C (C.index 20_000_000)

def zipFlatFlatUpTo (C : Cde) (limit : C.Exp Acc .index) (xs ys : C.Arr .u32) : C.Stm Unit .u32 :=
  sumIndices C (C.indexProductUpTo (C.arrayLen xs) (C.arrayLen ys) limit) fun i =>
    atPair C xs ys i (· * ·) + atPair C ys xs i (· - ·)

def zipFlatFlat (C : Cde) : C.Arr .u32 → C.Arr .u32 → C.Stm Unit .u32 :=
  zipFlatFlatUpTo C (C.index 200_000_000)

def bothInBounds {σ : Type} {t : Cde.Ty} (C : Cde) (xs ys : C.Arr t) (i j : C.Mut σ .index) :
    C.Exp σ .bool :=
  C.and (C.indexLt (C.dref i) (C.arrayLen xs)) (C.indexLt (C.dref j) (C.arrayLen ys))

def advance {σ : Type} {t : Cde.Ty} (C : Cde) (input : C.Arr t) (i : C.Mut σ .index) : C.Stm σ .unit :=
  cde { i := C.indexNext i (C.arrayLen input) }

/-- Bind two independent array indices, starting at zero. -/
def withIndices {σ : Type} {t : Cde.Ty} (C : Cde)
    (body : C.Mut (Nat × Nat × σ) .index → C.Mut (Nat × Nat × σ) .index → C.Stm (Nat × Nat × σ) t) :
    C.Stm σ t :=
  cde {
    let mut i : .index := 0
    let mut j : .index := 0
    body i j
  }

/-- Use a previously allocated local inside a pair of index bindings. -/
abbrev underIndices {σ : Type} {t : Cde.Ty} (C : Cde) (x : C.Mut σ t) : C.Mut (Nat × Nat × σ) t :=
  C.weakenMut (C.weakenMut x)

/-- A rejected word advances only its own cursor. A matching pair advances both. -/
def filterLoop {σ : Type} (C : Cde) (xs ys : C.Arr .u32)
    (sum : C.Mut σ .u32) (i j : C.Mut σ .index) : C.Stm σ .unit :=
  cde {
    while bothInBounds C xs ys i j do
      let x := xs[i]
      if x > 7 then
        let y := ys[j]
        if y > 5 then
          sum += x + y
          advance C xs i
          advance C ys j
        else
          advance C ys j
      else
        advance C xs i
  }

def zipFilterFilter (C : Cde) (xs ys : C.Arr .u32) : C.Stm Unit .u32 :=
  cde {
    let mut sum : .u32 := 0
    do
      let mut i : .index := 0
      let mut j : .index := 0
      filterLoop C xs ys sum i j
    return sum
  }

/-- Move past one decoded bit. Byte 255 ends after its last zero. -/
def advanceBit {σ : Type} (C : Cde) (input : C.Arr .u8)
    (i offset : C.Mut σ .index) (byte : C.Exp σ .index) : C.Stm σ .unit :=
  let next := C.indexNext (C.dref offset) (C.index 255)
  let width := C.indexNext byte (C.index 255)
  cde {
    if next == width then
      advance C input i
      offset := 0
    else
      offset := next
  }

/-- Count a true bit once even when both inputs have a terminating bit at this position. -/
def decodeStep {σ : Type} (C : Cde) (xs ys : C.Arr .u8)
    (sum : C.Mut σ .u32) (i j leftOffset rightOffset : C.Mut σ .index) : C.Stm σ .unit :=
  cde {
    let x := C.byteIndex xs[i]
    let y := C.byteIndex ys[j]
    if leftOffset == x || rightOffset == y then
      sum += 1
    advanceBit C xs i leftOffset x
    advanceBit C ys j rightOffset y
  }

def decodeLoop {σ : Type} (C : Cde) (xs ys : C.Arr .u8)
    (sum : C.Mut σ .u32) (i j leftOffset rightOffset : C.Mut σ .index) : C.Stm σ .unit :=
  cde {
    while bothInBounds C xs ys i j do
      decodeStep C xs ys sum i j leftOffset rightOffset
  }

def decoding (C : Cde) (xs ys : C.Arr .u8) : C.Stm Unit .u32 :=
  cde {
    let mut sum : .u32 := 0
    do
      let mut i : .index := 0
      let mut j : .index := 0
      let mut leftOffset : .index := 0
      let mut rightOffset : .index := 0
      decodeLoop C xs ys sum i j leftOffset rightOffset
    return sum
  }

end LeanGen.Examples.Strymonas.Benchmarks.Kernel
