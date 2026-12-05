import LeanGen.Cde.Notation

/-! Low-level final kernels from `benchmarks/benchmark_abstract.ml` in the UInt32 backend. -/

set_option autoImplicit false

namespace LeanGen.Examples.Strymonas.Benchmarks.Kernel

open scoped LeanGen.Cde

def sum (B : Cde) (input : B.Arr UInt32) : B.Stm Unit UInt32 :=
  cde {
    let mut acc : UInt32 := 0
    for x in input do
      acc += x
    return acc
  }

def sumOfSquares {α : Type} [OfNat α 0] (B : Cde) [CdeEx.Num B α] (input : B.Arr α) : B.Stm Unit α :=
  cde {
    let mut sum : α := 0
    for x in input do
      sum += x * x
    return sum
  }

def sumOfSquaresEven (B : Cde) (input : B.Arr UInt32) : B.Stm Unit UInt32 :=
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
def sumRows (B : Cde) (xs ys : B.Arr UInt32)
    (value : B.Exp Acc UInt32 → B.Exp Acc UInt32 → B.Exp Acc UInt32) : B.Stm Unit UInt32 :=
  cde {
    let mut sum : UInt32 := 0
    for x in xs do
      for y in ys do
        sum += value x y
    return sum
  }

def cart (B : Cde) (xs ys : B.Arr UInt32) : B.Stm Unit UInt32 :=
  sumRows B xs ys (· * ·)

def flatMapAfterZipWith (B : Cde) (xs ys : B.Arr UInt32) : B.Stm Unit UInt32 :=
  sumRows B xs ys fun x y => y + (x + x)

/-- Sum exactly the values at indices below the bound. -/
def sumIndices (B : Cde) (count : B.Exp Acc Nat)
    (value : B.Exp Acc Nat → B.Exp Acc UInt32) : B.Stm Unit UInt32 :=
  cde {
    let mut sum : UInt32 := 0
    for i in [:count] do
      sum += value i
    return sum
  }

def dotProduct (B : Cde) (xs ys : B.Arr UInt32) : B.Stm Unit UInt32 :=
  cde {
    let mut sum : UInt32 := 0
    for i in [:B.indexMin (B.arrayLen xs) (B.arrayLen ys)] do
      sum += xs[i] * ys[i]
    return sum
  }

/-- Look up a pair in a virtual row-major matrix. No intermediate array is emitted. -/
def atPair (B : Cde) (xs ys : B.Arr UInt32) (i : B.Exp Acc Nat)
    (combine : B.Exp Acc UInt32 → B.Exp Acc UInt32 → B.Exp Acc UInt32) : B.Exp Acc UInt32 :=
  let width := B.arrayLen ys
  combine (B.arrayGet' xs (B.indexDiv i width)) (B.arrayGet' ys (B.indexMod i width))

def zipWithAfterFlatMap (B : Cde) (xs ys : B.Arr UInt32) : B.Stm Unit UInt32 :=
  let n := B.arrayLen xs
  sumIndices B (B.indexProductUpTo n (B.arrayLen ys) n) fun i =>
    B.arrayGet' xs i + atPair B xs ys i (fun x y => y + x)

def flatMapTakeUpTo (B : Cde) (limit : B.Exp Acc Nat) (xs ys : B.Arr UInt32) : B.Stm Unit UInt32 :=
  sumIndices B (B.indexProductUpTo (B.arrayLen xs) (B.arrayLen ys) limit) fun i =>
    atPair B xs ys i (· * ·)

def flatMapTake (B : Cde) : B.Arr UInt32 → B.Arr UInt32 → B.Stm Unit UInt32 :=
  flatMapTakeUpTo B (B.index 20_000_000)

def zipFlatFlatUpTo (B : Cde) (limit : B.Exp Acc Nat) (xs ys : B.Arr UInt32) : B.Stm Unit UInt32 :=
  sumIndices B (B.indexProductUpTo (B.arrayLen xs) (B.arrayLen ys) limit) fun i =>
    atPair B xs ys i (· * ·) + atPair B ys xs i (· - ·)

def zipFlatFlat (B : Cde) : B.Arr UInt32 → B.Arr UInt32 → B.Stm Unit UInt32 :=
  zipFlatFlatUpTo B (B.index 200_000_000)

def bothInBounds {σ α : Type} (B : Cde) (xs ys : B.Arr α) (i j : B.Mut σ Nat) :
    B.Exp σ Bool :=
  B.and (B.indexLt (B.dref i) (B.arrayLen xs)) (B.indexLt (B.dref j) (B.arrayLen ys))

def advance {σ α : Type} (B : Cde) (input : B.Arr α) (i : B.Mut σ Nat) : B.Stm σ Unit :=
  cde { i := B.indexNext i (B.arrayLen input) }

/-- Bind two independent array indices, starting at zero. -/
def withIndices {σ α : Type} (B : Cde)
    (body : B.Mut (Nat × Nat × σ) Nat → B.Mut (Nat × Nat × σ) Nat → B.Stm (Nat × Nat × σ) α) :
    B.Stm σ α :=
  cde {
    let mut i : Nat := 0
    let mut j : Nat := 0
    body i j
  }

/-- Use a previously allocated local inside a pair of index bindings. -/
abbrev underIndices {σ α : Type} (B : Cde) (x : B.Mut σ α) : B.Mut (Nat × Nat × σ) α :=
  B.weakenMut (B.weakenMut x)

/-- A rejected word advances only its own cursor. A matching pair advances both. -/
def filterLoop {σ : Type} (B : Cde) (xs ys : B.Arr UInt32)
    (sum : B.Mut σ UInt32) (i j : B.Mut σ Nat) : B.Stm σ Unit :=
  cde {
    while bothInBounds B xs ys i j do
      let x := xs[i]
      if x > 7 then
        let y := ys[j]
        if y > 5 then
          sum += x + y
          advance B xs i
          advance B ys j
        else
          advance B ys j
      else
        advance B xs i
  }

def zipFilterFilter (B : Cde) (xs ys : B.Arr UInt32) : B.Stm Unit UInt32 :=
  cde {
    let mut sum : UInt32 := 0
    do
      let mut i : Nat := 0
      let mut j : Nat := 0
      filterLoop B xs ys sum i j
    return sum
  }

/-- Move past one decoded bit. Byte 255 ends after its last zero. -/
def advanceBit {σ : Type} (B : Cde) (input : B.Arr UInt8)
    (i offset : B.Mut σ Nat) (byte : B.Exp σ Nat) : B.Stm σ Unit :=
  let next := B.indexNext (B.dref offset) (B.index 255)
  let width := B.indexNext byte (B.index 255)
  cde {
    if next == width then
      advance B input i
      offset := 0
    else
      offset := next
  }

/-- Count a true bit once even when both inputs have a terminating bit at this position. -/
def decodeStep {σ : Type} (B : Cde) (xs ys : B.Arr UInt8)
    (sum : B.Mut σ UInt32) (i j leftOffset rightOffset : B.Mut σ Nat) : B.Stm σ Unit :=
  cde {
    let x := B.byteIndex xs[i]
    let y := B.byteIndex ys[j]
    if leftOffset == x || rightOffset == y then
      sum += 1
    advanceBit B xs i leftOffset x
    advanceBit B ys j rightOffset y
  }

def decodeLoop {σ : Type} (B : Cde) (xs ys : B.Arr UInt8)
    (sum : B.Mut σ UInt32) (i j leftOffset rightOffset : B.Mut σ Nat) : B.Stm σ Unit :=
  cde {
    while bothInBounds B xs ys i j do
      decodeStep B xs ys sum i j leftOffset rightOffset
  }

def decoding (B : Cde) (xs ys : B.Arr UInt8) : B.Stm Unit UInt32 :=
  cde {
    let mut sum : UInt32 := 0
    do
      let mut i : Nat := 0
      let mut j : Nat := 0
      let mut leftOffset : Nat := 0
      let mut rightOffset : Nat := 0
      decodeLoop B xs ys sum i j leftOffset rightOffset
    return sum
  }

end LeanGen.Examples.Strymonas.Benchmarks.Kernel
