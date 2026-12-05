import LeanGen.Cde.Notation

/-! Low-level final kernels from `benchmarks/benchmark_abstract.ml`. -/

set_option autoImplicit false

namespace LeanGen.Examples.Strymonas.Benchmarks.Kernel

open scoped LeanGen.Cde

def sum (C : Cde) {n : Cde.Extent} (input : C.Exp Unit (.array n .u32)) : C.Stm Unit .u32 :=
  cde {
    let mut acc : .u32 := 0
    for x in input do
      acc += x
    return acc
  }

def sumOfSquares {k : Cde.Scalar} (C : Cde) {n : Cde.Extent} (input : C.Exp Unit (.array n (.scalar k))) :
    C.Stm Unit (.scalar k) :=
  cde {
    let mut sum : .scalar k := 0
    for x in input do
      sum += x * x
    return sum
  }

def sumOfSquaresEven (C : Cde) {n : Cde.Extent} (input : C.Exp Unit (.array n .u32)) : C.Stm Unit .u32 :=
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
def sumRows (C : Cde) {n m : Cde.Extent}
    (xs : C.Exp Unit (.array n .u32)) (ys : C.Exp Unit (.array m .u32))
    (value : C.Exp Acc .u32 → C.Exp Acc .u32 → C.Exp Acc .u32) : C.Stm Unit .u32 :=
  cde {
    let mut sum : .u32 := 0
    for x in xs do
      for y in ys do
        sum += value x y
    return sum
  }

def cart (C : Cde) {n m : Cde.Extent}
    (xs : C.Exp Unit (.array n .u32)) (ys : C.Exp Unit (.array m .u32)) : C.Stm Unit .u32 :=
  sumRows C xs ys (· * ·)

def flatMapAfterZipWith (C : Cde) {n m : Cde.Extent}
    (xs : C.Exp Unit (.array n .u32)) (ys : C.Exp Unit (.array m .u32)) : C.Stm Unit .u32 :=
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

def dotProduct (C : Cde) {n m : Cde.Extent}
    (xs : C.Exp Unit (.array n .u32)) (ys : C.Exp Unit (.array m .u32)) : C.Stm Unit .u32 :=
  cde {
    let mut sum : .u32 := 0
    for i in [:C.indexMin (C.extent n) (C.extent m)] do
      sum += C.getAtIndex xs i * C.getAtIndex ys i
    return sum
  }

/-- Look up a pair in a virtual row-major matrix. No intermediate array is emitted. -/
def atPair (C : Cde) {n m : Cde.Extent}
    (xs : C.Exp Unit (.array n .u32)) (ys : C.Exp Unit (.array m .u32)) (i : C.Exp Acc .index)
    (combine : C.Exp Acc .u32 → C.Exp Acc .u32 → C.Exp Acc .u32) : C.Exp Acc .u32 :=
  let width := C.extent m
  combine (C.getAtIndex (C.weaken xs) (C.indexDiv i width)) (C.getAtIndex (C.weaken ys) (C.indexMod i width))

def zipWithAfterFlatMap (C : Cde) {n m : Cde.Extent}
    (xs : C.Exp Unit (.array n .u32)) (ys : C.Exp Unit (.array m .u32)) : C.Stm Unit .u32 :=
  let limit := C.extent n
  sumIndices C (C.indexProductUpTo limit (C.extent m) limit) fun i =>
    C.getAtIndex (C.weaken xs) i + atPair C xs ys i (fun x y => y + x)

def flatMapTakeUpTo (C : Cde) {n m : Cde.Extent} (limit : C.Exp Acc .index)
    (xs : C.Exp Unit (.array n .u32)) (ys : C.Exp Unit (.array m .u32)) : C.Stm Unit .u32 :=
  sumIndices C (C.indexProductUpTo (C.extent n) (C.extent m) limit) fun i =>
    atPair C xs ys i (· * ·)

def flatMapTake (C : Cde) {n m : Cde.Extent} : C.Exp Unit (.array n .u32) → C.Exp Unit (.array m .u32) → C.Stm Unit .u32 :=
  flatMapTakeUpTo C (C.index 20_000_000)

def zipFlatFlatUpTo (C : Cde) {n m : Cde.Extent} (limit : C.Exp Acc .index)
    (xs : C.Exp Unit (.array n .u32)) (ys : C.Exp Unit (.array m .u32)) : C.Stm Unit .u32 :=
  sumIndices C (C.indexProductUpTo (C.extent n) (C.extent m) limit) fun i =>
    atPair C xs ys i (· * ·) + atPair C ys xs i (· - ·)

def zipFlatFlat (C : Cde) {n m : Cde.Extent} : C.Exp Unit (.array n .u32) → C.Exp Unit (.array m .u32) → C.Stm Unit .u32 :=
  zipFlatFlatUpTo C (C.index 200_000_000)

def bothInBounds {σ : Type} (C : Cde) (n m : Cde.Extent) (i j : C.Local σ .index) :
    C.Exp σ .bool :=
  C.and (C.indexLt (C.dref i) (C.extent n)) (C.indexLt (C.dref j) (C.extent m))

def advance {σ : Type} (C : Cde) (bound : Cde.Extent) (i : C.Local σ .index) : C.Stm σ .unit :=
  cde { i := C.indexNext i (C.extent bound) }

/-- Bind two independent array indices, starting at zero. -/
def withIndices {σ : Type} {t : Cde.Ty} (C : Cde) [Cde.Live σ C.sizes t] [Cde.RegionOf C.sizes σ]
    (body : C.Local (Nat × Nat × σ) .index → C.Local (Nat × Nat × σ) .index → C.Stm (Nat × Nat × σ) t) :
    C.Stm σ t :=
  haveI : Cde.Live (Nat × σ) C.sizes t := Cde.Live.weaken
  cde {
    let mut i : .index := 0
    let mut j : .index := 0
    body i j
  }

/-- Use a previously allocated local inside a pair of index bindings. -/
abbrev underIndices {σ : Type} {t : Cde.Ty} (C : Cde) (x : C.Local σ t) : C.Local (Nat × Nat × σ) t :=
  C.weakenLocal (C.weakenLocal x)

/-- A rejected word advances only its own cursor. A matching pair advances both. -/
def filterLoop {σ : Type} (C : Cde) {n m : Cde.Extent}
    (xs : C.Exp σ (.array n .u32)) (ys : C.Exp σ (.array m .u32))
    (sum : C.Local σ .u32) (i j : C.Local σ .index) : C.Stm σ .unit :=
  cde {
    while bothInBounds C n m i j do
      let x := C.getAtIndex xs i
      if x > 7 then
        let y := C.getAtIndex ys j
        if y > 5 then
          sum += x + y
          advance C n i
          advance C m j
        else
          advance C m j
      else
        advance C n i
  }

def zipFilterFilter (C : Cde) {n m : Cde.Extent}
    (xs : C.Exp Unit (.array n .u32)) (ys : C.Exp Unit (.array m .u32)) : C.Stm Unit .u32 :=
  cde {
    let mut sum : .u32 := 0
    do
      let mut i : .index := 0
      let mut j : .index := 0
      filterLoop C xs ys sum i j
    return sum
  }

/-- Move past one decoded bit. Byte 255 ends after its last zero. -/
def advanceBit {σ : Type} (C : Cde) (bound : Cde.Extent)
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
def decodeStep {σ : Type} (C : Cde) {n m : Cde.Extent}
    (xs : C.Exp σ (.array n .u8)) (ys : C.Exp σ (.array m .u8))
    (sum : C.Local σ .u32) (i j leftOffset rightOffset : C.Local σ .index) : C.Stm σ .unit :=
  cde {
    let x := C.byteIndex (C.getAtIndex xs i)
    let y := C.byteIndex (C.getAtIndex ys j)
    if leftOffset == x || rightOffset == y then
      sum += 1
    advanceBit C n i leftOffset x
    advanceBit C m j rightOffset y
  }

def decodeLoop {σ : Type} (C : Cde) {n m : Cde.Extent}
    (xs : C.Exp σ (.array n .u8)) (ys : C.Exp σ (.array m .u8))
    (sum : C.Local σ .u32) (i j leftOffset rightOffset : C.Local σ .index) : C.Stm σ .unit :=
  cde {
    while bothInBounds C n m i j do
      decodeStep C xs ys sum i j leftOffset rightOffset
  }

def decoding (C : Cde) {n m : Cde.Extent}
    (xs : C.Exp Unit (.array n .u8)) (ys : C.Exp Unit (.array m .u8)) : C.Stm Unit .u32 :=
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
