import LeanGen.Cde.Notation

/-! Low-level final kernels from `benchmarks/benchmark_abstract.ml`. -/

set_option autoImplicit false

namespace LeanGen.Examples.Strymonas.Benchmarks.Kernel

open scoped LeanGen.Cde

def sum (C : Cde) (input : C.Arr UInt32) : C.Stm Unit UInt32 :=
  cde {
    let mut acc : UInt32 := 0
    for x in input do
      acc += x
    return acc
  }

def sumOfSquares {α : Type} [OfNat α 0] [Cde.HasScalar α] (C : Cde) (input : C.Arr α) :
    C.Stm Unit α :=
  cde {
    let mut sum : α := 0
    for x in input do
      sum += x * x
    return sum
  }

def sumOfSquaresEven (C : Cde) (input : C.Arr UInt32) : C.Stm Unit UInt32 :=
  cde {
    let mut sum : UInt32 := 0
    for x in input do
      if x % 2 == 0 then
        sum += x * x
    return sum
  }

/-- State while reducing into the kernel's single result word. -/
abbrev Acc := UInt32 × Unit

/-- Nested loops visit the Cartesian product in row-major order. -/
def sumRows (C : Cde) (xs ys : C.Arr UInt32)
    (value : C.Exp Acc UInt32 → C.Exp Acc UInt32 → C.Exp Acc UInt32) : C.Stm Unit UInt32 :=
  cde {
    let mut sum : UInt32 := 0
    for x in xs do
      for y in ys do
        sum += value x y
    return sum
  }

def cart (C : Cde) (xs ys : C.Arr UInt32) : C.Stm Unit UInt32 :=
  sumRows C xs ys (· * ·)

def flatMapAfterZipWith (C : Cde) (xs ys : C.Arr UInt32) : C.Stm Unit UInt32 :=
  sumRows C xs ys fun x y => y + (x + x)

/-- Sum exactly the values at indices below the bound. -/
def sumIndices (C : Cde) (count : C.Exp Acc Nat)
    (value : C.Exp Acc Nat → C.Exp Acc UInt32) : C.Stm Unit UInt32 :=
  cde {
    let mut sum : UInt32 := 0
    for i in [:count] do
      sum += value i
    return sum
  }

def dotProduct (C : Cde) (xs ys : C.Arr UInt32) : C.Stm Unit UInt32 :=
  cde {
    let mut sum : UInt32 := 0
    for i in [:C.indexMin (C.arrayLen xs) (C.arrayLen ys)] do
      sum += xs[i] * ys[i]
    return sum
  }

/-- Look up a pair in a virtual row-major matrix. No intermediate array is emitted. -/
def atPair (C : Cde) (xs ys : C.Arr UInt32) (i : C.Exp Acc Nat)
    (combine : C.Exp Acc UInt32 → C.Exp Acc UInt32 → C.Exp Acc UInt32) : C.Exp Acc UInt32 :=
  let width := C.arrayLen ys
  combine (C.arrayGet' xs (C.indexDiv i width)) (C.arrayGet' ys (C.indexMod i width))

def zipWithAfterFlatMap (C : Cde) (xs ys : C.Arr UInt32) : C.Stm Unit UInt32 :=
  let n := C.arrayLen xs
  sumIndices C (C.indexProductUpTo n (C.arrayLen ys) n) fun i =>
    C.arrayGet' xs i + atPair C xs ys i (fun x y => y + x)

def flatMapTakeUpTo (C : Cde) (limit : C.Exp Acc Nat) (xs ys : C.Arr UInt32) : C.Stm Unit UInt32 :=
  sumIndices C (C.indexProductUpTo (C.arrayLen xs) (C.arrayLen ys) limit) fun i =>
    atPair C xs ys i (· * ·)

def flatMapTake (C : Cde) : C.Arr UInt32 → C.Arr UInt32 → C.Stm Unit UInt32 :=
  flatMapTakeUpTo C (C.index 20_000_000)

def zipFlatFlatUpTo (C : Cde) (limit : C.Exp Acc Nat) (xs ys : C.Arr UInt32) : C.Stm Unit UInt32 :=
  sumIndices C (C.indexProductUpTo (C.arrayLen xs) (C.arrayLen ys) limit) fun i =>
    atPair C xs ys i (· * ·) + atPair C ys xs i (· - ·)

def zipFlatFlat (C : Cde) : C.Arr UInt32 → C.Arr UInt32 → C.Stm Unit UInt32 :=
  zipFlatFlatUpTo C (C.index 200_000_000)

def bothInBounds {σ α : Type} (C : Cde) (xs ys : C.Arr α) (i j : C.Mut σ Nat) :
    C.Exp σ Bool :=
  C.and (C.indexLt (C.dref i) (C.arrayLen xs)) (C.indexLt (C.dref j) (C.arrayLen ys))

def advance {σ α : Type} (C : Cde) (input : C.Arr α) (i : C.Mut σ Nat) : C.Stm σ Unit :=
  cde { i := C.indexNext i (C.arrayLen input) }

/-- Bind two independent array indices, starting at zero. -/
def withIndices {σ α : Type} (C : Cde)
    (body : C.Mut (Nat × Nat × σ) Nat → C.Mut (Nat × Nat × σ) Nat → C.Stm (Nat × Nat × σ) α) :
    C.Stm σ α :=
  cde {
    let mut i : Nat := 0
    let mut j : Nat := 0
    body i j
  }

/-- Use a previously allocated local inside a pair of index bindings. -/
abbrev underIndices {σ α : Type} (C : Cde) (x : C.Mut σ α) : C.Mut (Nat × Nat × σ) α :=
  C.weakenMut (C.weakenMut x)

/-- A rejected word advances only its own cursor. A matching pair advances both. -/
def filterLoop {σ : Type} (C : Cde) (xs ys : C.Arr UInt32)
    (sum : C.Mut σ UInt32) (i j : C.Mut σ Nat) : C.Stm σ Unit :=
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

def zipFilterFilter (C : Cde) (xs ys : C.Arr UInt32) : C.Stm Unit UInt32 :=
  cde {
    let mut sum : UInt32 := 0
    do
      let mut i : Nat := 0
      let mut j : Nat := 0
      filterLoop C xs ys sum i j
    return sum
  }

/-- Move past one decoded bit. Byte 255 ends after its last zero. -/
def advanceBit {σ : Type} (C : Cde) (input : C.Arr UInt8)
    (i offset : C.Mut σ Nat) (byte : C.Exp σ Nat) : C.Stm σ Unit :=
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
def decodeStep {σ : Type} (C : Cde) (xs ys : C.Arr UInt8)
    (sum : C.Mut σ UInt32) (i j leftOffset rightOffset : C.Mut σ Nat) : C.Stm σ Unit :=
  cde {
    let x := C.byteIndex xs[i]
    let y := C.byteIndex ys[j]
    if leftOffset == x || rightOffset == y then
      sum += 1
    advanceBit C xs i leftOffset x
    advanceBit C ys j rightOffset y
  }

def decodeLoop {σ : Type} (C : Cde) (xs ys : C.Arr UInt8)
    (sum : C.Mut σ UInt32) (i j leftOffset rightOffset : C.Mut σ Nat) : C.Stm σ Unit :=
  cde {
    while bothInBounds C xs ys i j do
      decodeStep C xs ys sum i j leftOffset rightOffset
  }

def decoding (C : Cde) (xs ys : C.Arr UInt8) : C.Stm Unit UInt32 :=
  cde {
    let mut sum : UInt32 := 0
    do
      let mut i : Nat := 0
      let mut j : Nat := 0
      let mut leftOffset : Nat := 0
      let mut rightOffset : Nat := 0
      decodeLoop C xs ys sum i j leftOffset rightOffset
    return sum
  }

end LeanGen.Examples.Strymonas.Benchmarks.Kernel
