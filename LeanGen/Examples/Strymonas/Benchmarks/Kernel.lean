import LeanGen.Cde.Notation

/-! Low-level final kernels from `benchmarks/benchmark_abstract.ml` in the UInt32 backend. -/

set_option autoImplicit false

namespace LeanGen.Examples.Strymonas.Benchmarks.Kernel

open scoped LeanGen.Cde

def sum (B : Cde) (input : B.Arr UInt32) : B.Stm Unit UInt32 :=
  B.withAccumulator (B.u32 0) fun acc =>
    B.forArray input fun x => acc += x

def sumOfSquares (B : Cde) (input : B.Arr UInt32) : B.Stm Unit UInt32 :=
  B.withAccumulator (B.u32 0) fun sum =>
    B.forArray input fun x =>
      sum += x * x

def sumOfSquaresEven (B : Cde) (input : B.Arr UInt32) : B.Stm Unit UInt32 :=
  B.withAccumulator (B.u32 0) fun sum =>
    B.forArray input fun x =>
      B.if_ (B.equal (B.modConst x 2) (B.u32 0)) (sum += x * x) B.unit

/-- State while reducing into the kernel's single result word. -/
abbrev Acc := UInt32 × Unit

/-- Nested loops visit the Cartesian product in row-major order. -/
def sumRows (B : Cde) (xs ys : B.Arr UInt32)
    (value : B.Exp Acc UInt32 → B.Exp Acc UInt32 → B.Exp Acc UInt32) : B.Stm Unit UInt32 :=
  B.withAccumulator (B.u32 0) fun sum =>
    B.forArray xs fun x =>
      B.forArray ys fun y => sum += value x y

def cart (B : Cde) (xs ys : B.Arr UInt32) : B.Stm Unit UInt32 :=
  sumRows B xs ys (· * ·)

def flatMapAfterZipWith (B : Cde) (xs ys : B.Arr UInt32) : B.Stm Unit UInt32 :=
  sumRows B xs ys fun x y => y + (x + x)

/-- Sum exactly the values at indices below the bound. -/
def sumIndices (B : Cde) (count : B.Exp Acc Nat)
    (value : B.Exp Acc Nat → B.Exp Acc UInt32) : B.Stm Unit UInt32 :=
  B.withAccumulator (B.u32 0) fun sum =>
    B.for_ (B.index 0) count fun i => sum += value i

def dotProduct (B : Cde) (xs ys : B.Arr UInt32) : B.Stm Unit UInt32 :=
  sumIndices B (B.indexMin (B.arrayLen xs) (B.arrayLen ys)) fun i =>
    B.arrayGet' xs i * B.arrayGet' ys i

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
  B.assign i (B.indexNext (B.dref i) (B.arrayLen input))

/-- Bind two independent array indices, starting at zero. -/
def withIndices {σ α : Type} (B : Cde)
    (body : B.Mut (Nat × Nat × σ) Nat → B.Mut (Nat × Nat × σ) Nat → B.Stm (Nat × Nat × σ) α) :
    B.Stm σ α :=
  B.newRef (B.index 0) fun i =>
    B.newRef (B.index 0) fun j => body (B.weakenMut i) j

/-- Use a previously allocated local inside a pair of index bindings. -/
abbrev underIndices {σ α : Type} (B : Cde) (x : B.Mut σ α) : B.Mut (Nat × Nat × σ) α :=
  B.weakenMut (B.weakenMut x)

/-- A rejected word advances only its own cursor. A matching pair advances both. -/
def filterLoop {σ : Type} (B : Cde) (xs ys : B.Arr UInt32)
    (sum : B.Mut σ UInt32) (i j : B.Mut σ Nat) : B.Stm σ Unit :=
  B.while_ (bothInBounds B xs ys i j) <|
    B.arrayGet xs (B.dref i) fun x =>
      B.if_ (B.gt x (B.u32 7))
        (B.arrayGet ys (B.dref j) fun y =>
          B.if_ (B.gt y (B.u32 5))
            (B.seq (sum += x + y) (B.seq (advance B xs i) (advance B ys j)))
            (advance B ys j))
        (advance B xs i)

def zipFilterFilter (B : Cde) (xs ys : B.Arr UInt32) : B.Stm Unit UInt32 :=
  B.withAccumulator (B.u32 0) fun sum =>
    withIndices B fun i j => filterLoop B xs ys (underIndices B sum) i j

/-- Move past one decoded bit. Byte 255 ends after its last zero. -/
def advanceBit {σ : Type} (B : Cde) (input : B.Arr UInt8)
    (i offset : B.Mut σ Nat) (byte : B.Exp σ Nat) : B.Stm σ Unit :=
  let next := B.indexNext (B.dref offset) (B.index 255)
  let width := B.indexNext byte (B.index 255)
  B.if_ (B.indexEq next width)
    (B.seq (advance B input i) (B.assign offset (B.index 0)))
    (B.assign offset next)

/-- Count a true bit once even when both inputs have a terminating bit at this position. -/
def decodeStep {σ : Type} (B : Cde) (xs ys : B.Arr UInt8)
    (sum : B.Mut σ UInt32) (i j leftOffset rightOffset : B.Mut σ Nat) : B.Stm σ Unit :=
  B.letL (B.byteIndex (B.arrayGet' xs (B.dref i))) fun x =>
    B.letL (B.byteIndex (B.arrayGet' ys (B.dref j))) fun y =>
      let hit := B.or (B.indexEq (B.dref leftOffset) x) (B.indexEq (B.dref rightOffset) y)
      B.seq (B.if_ hit (sum += B.u32 1) B.unit) <|
        B.seq (advanceBit B xs i leftOffset x) (advanceBit B ys j rightOffset y)

def decodeLoop {σ : Type} (B : Cde) (xs ys : B.Arr UInt8)
    (sum : B.Mut σ UInt32) (i j leftOffset rightOffset : B.Mut σ Nat) : B.Stm σ Unit :=
  B.while_ (bothInBounds B xs ys i j) (decodeStep B xs ys sum i j leftOffset rightOffset)

def decoding (B : Cde) (xs ys : B.Arr UInt8) : B.Stm Unit UInt32 :=
  B.withAccumulator (B.u32 0) fun sum =>
    withIndices B fun i j =>
      let sum := underIndices B sum
      withIndices B fun leftOffset rightOffset =>
        decodeLoop B xs ys (underIndices B sum) (underIndices B i) (underIndices B j)
          leftOffset rightOffset

end LeanGen.Examples.Strymonas.Benchmarks.Kernel
