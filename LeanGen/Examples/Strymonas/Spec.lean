/-! Ordinary Lean specifications for the introductory Strymonas examples.
Lists preserve emission order. Integer/float joins use finite values whose truncation fits
the source integer type. -/

set_option autoImplicit false

namespace LeanGen.Examples.Strymonas.Spec

/-- The first `n` values of the upstream `ex1`, which starts squaring at one. -/
def ex1 (n : Nat) : List Nat :=
  List.range' 1 n |>.map fun i => i * i

def selectSquares (squares : List Nat) : List Nat :=
  squares
    |>.filter (fun x => x % 17 > 7)
    |>.take 10

/-- One complete period of candidate residues supplies all ten requested values. -/
def ex2 : UInt32 :=
  ex1 17
    |> selectSquares
    |>.sum
    |>.toUInt32

/-- Literal, locally allocated, and argument arrays all use this shortest-input dot product. -/
def exDot (xs ys : List Int) : Int :=
  xs
    |>.zipWith (· * ·) ys
    |>.sum

def cart {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  xs |>.flatMap fun x => ys |>.map fun y => (x, y)

def join1 (xs : List Int) (ys : List Float) : List (Int × Float) :=
  cart xs ys |>.filter fun (x, y) => x == (y |>.toInt64 |>.toInt)

def join {α : Type} (left : List (α × Int)) (right : List (Int × Float)) : List (α × Float) :=
  cart left right |>.filterMap fun ((key, i), (j, value)) =>
    if i == j && (value |>.toInt64 |>.toInt) > 5 then some (key, value * 2) else none

/-- The upstream empty input emits the target's maximum and minimum integer sentinels. -/
def minMax (maxInt minInt : Int) (xs : List Int) : Int × Int :=
  xs |>.foldl (fun (lo, hi) x => (min lo x, max hi x)) (maxInt, minInt)

/-- The shared producer is read by two independent cursors. -/
def sameSt : UInt32 :=
  let xs := List.range' 1 10
  let multiples := xs |>.filter fun x => x % 3 == 0
  xs
    |>.zipWith (· + ·) multiples
    |>.sum
    |>.toUInt32

/-- Each group of three consecutive naturals supplies at least one even value on the right. -/
def paperTest : List (Nat × Nat) :=
  let square := fun (x : Nat) => x * x
  let even := fun (x : Nat) => x % 2 == 0
  let left := [0, 1, 2, 3]
    |>.map square
    |>.take 12
    |>.filter even
    |>.map square
  let right := List.range' 1 left.length
    |>.flatMap (fun x => List.range' (x + 1) 3)
    |>.filter even
  left |>.zip right

end LeanGen.Examples.Strymonas.Spec
