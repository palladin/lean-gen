import LeanGenTests.Fixtures.SumOfSquares.Spec

set_option autoImplicit false

namespace LeanGenTests.Fixtures.Procedures.Spec

def square (x : UInt64) := x * x
def squarePlusOne (x : UInt64) := square x + 1

abbrev sumOfSquares : List UInt64 → UInt64 := SumOfSquares.Spec.sumOfSquares

/-- One complete period of square residues modulo 17. -/
def squarePrefix : List Nat :=
  List.range' 1 17 |>.map fun i => i * i

def selectSquares (squares : List Nat) : List Nat :=
  squares |>.filter (fun x => x % 17 > 7) |>.take 10

def filteredSquares : UInt32 :=
  squarePrefix |> selectSquares |>.sum |>.toUInt32

def pairedCursors : UInt32 :=
  let xs := List.range' 1 10
  let multiples := xs |>.filter fun x => x % 3 == 0
  xs |>.zipWith (· + ·) multiples |>.sum |>.toUInt32

end LeanGenTests.Fixtures.Procedures.Spec
