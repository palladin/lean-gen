import LeanGen.Examples.Strymonas.RunLengthEncoding.Spec

/-! Selected workloads from Strymonas v2.1.1's `benchmarks/benchmark_abstract.ml`.
As in the upstream `sum_int_long`, each Int32 term is sign-extended at the fold.
Lean defines wrapping arithmetic even outside the range where signed C arithmetic is defined. -/

set_option autoImplicit false

namespace LeanGen.Examples.Strymonas.Benchmarks.Spec

def sum (xs : List Int32) : Int64 :=
  xs |>.foldl (fun acc x => acc + x.toInt64) 0

def sumOfSquares (xs : List Int32) : Int64 :=
  xs |>.map (fun x => x * x) |> sum

def sumOfSquaresEven (xs : List Int32) : Int64 :=
  xs
    |>.filter (fun x => x % 2 == 0)
    |> sumOfSquares

private def products (xs ys : List Int32) : List Int32 :=
  xs |>.flatMap fun x => ys |>.map (x * ·)

def cart (xs ys : List Int32) : Int64 :=
  products xs ys |> sum

def dotProduct (xs ys : List Int32) : Int64 :=
  xs
    |>.zipWith (· * ·) ys
    |> sum

def flatMapAfterZipWith (xs ys : List Int32) : Int64 :=
  xs
    |>.zipWith (· + ·) xs
    |>.flatMap (fun x => ys |>.map (· + x))
    |> sum

def zipWithAfterFlatMap (xs ys : List Int32) : Int64 :=
  let expanded := xs |>.flatMap fun x => ys |>.map (· + x)
  xs
    |>.zipWith (· + ·) expanded
    |> sum

def flatMapTakeUpTo (limit : Nat) (xs ys : List Int32) : Int64 :=
  products xs ys
    |>.take limit
    |> sum

def flatMapTake := flatMapTakeUpTo 20_000_000

def zipFilterFilter (xs ys : List Int32) : Int64 :=
  xs
    |>.filter (· > 7)
    |>.zipWith (· + ·) (ys |>.filter (· > 5))
    |> sum

def zipFlatFlatUpTo (limit : Nat) (xs ys : List Int32) : Int64 :=
  let differences := ys |>.flatMap fun y => xs |>.map (y - ·)
  products xs ys
    |>.zipWith (· + ·) differences
    |>.take limit
    |> sum

def zipFlatFlat := zipFlatFlatUpTo 200_000_000

def decoding (xs ys : List UInt8) : Int64 :=
  xs
    |> RunLengthEncoding.Spec.decode
    |>.zipWith (· || ·) (ys |> RunLengthEncoding.Spec.decode)
    |>.count true
    |> Int64.ofNat

end LeanGen.Examples.Strymonas.Benchmarks.Spec
