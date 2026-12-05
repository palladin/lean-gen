import LeanGen.Examples.Strymonas.RunLengthEncoding.Spec

/-! Selected workloads from Strymonas v2.1.1's `benchmarks/benchmark_abstract.ml`.
These specifications use modular UInt32 arithmetic and byte inputs for the decoder. -/

set_option autoImplicit false

namespace LeanGen.Examples.Strymonas.Benchmarks.Spec

def sum (xs : List UInt32) : UInt32 :=
  xs |>.foldl (· + ·) 0

def sumOfSquares {α : Type} [OfNat α 0] [Mul α] [Add α] (xs : List α) : α :=
  xs
    |>.map (fun x => x * x)
    |>.foldl (· + ·) 0

def sumOfSquaresEven (xs : List UInt32) : UInt32 :=
  xs
    |>.filter (fun x => x % 2 == 0)
    |> sumOfSquares

private def products (xs ys : List UInt32) : List UInt32 :=
  xs |>.flatMap fun x => ys |>.map (x * ·)

def cart (xs ys : List UInt32) : UInt32 :=
  products xs ys |> sum

def dotProduct (xs ys : List UInt32) : UInt32 :=
  xs
    |>.zipWith (· * ·) ys
    |> sum

def flatMapAfterZipWith (xs ys : List UInt32) : UInt32 :=
  xs
    |>.zipWith (· + ·) xs
    |>.flatMap (fun x => ys |>.map (· + x))
    |> sum

def zipWithAfterFlatMap (xs ys : List UInt32) : UInt32 :=
  let expanded := xs |>.flatMap fun x => ys |>.map (· + x)
  xs
    |>.zipWith (· + ·) expanded
    |> sum

def flatMapTakeUpTo (limit : Nat) (xs ys : List UInt32) : UInt32 :=
  products xs ys
    |>.take limit
    |> sum

def flatMapTake := flatMapTakeUpTo 20_000_000

def zipFilterFilter (xs ys : List UInt32) : UInt32 :=
  xs
    |>.filter (· > 7)
    |>.zipWith (· + ·) (ys |>.filter (· > 5))
    |> sum

def zipFlatFlatUpTo (limit : Nat) (xs ys : List UInt32) : UInt32 :=
  let differences := ys |>.flatMap fun y => xs |>.map (y - ·)
  products xs ys
    |>.zipWith (· + ·) differences
    |>.take limit
    |> sum

def zipFlatFlat := zipFlatFlatUpTo 200_000_000

def decoding (xs ys : List UInt8) : UInt32 :=
  xs
    |> RunLengthEncoding.Spec.decode
    |>.zipWith (· || ·) (ys |> RunLengthEncoding.Spec.decode)
    |>.count true
    |>.toUInt32

end LeanGen.Examples.Strymonas.Benchmarks.Spec
