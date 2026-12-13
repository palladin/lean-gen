/-! Finite reference outputs for the four examples in `examples/sliding-window/sliding_window.ml`.
Inputs are in the source integer range. Window sums are converted to signed 64-bit
integers before conversion to double precision. -/

set_option autoImplicit false

namespace LeanGen.Examples.SDR.SlidingWindow.Spec

/-- Emit an F64 average for each full window. -/
def averages (width : Nat) (xs : List Int) (_ : 0 < width := by decide) : List Float :=
  List.range (xs.length + 1 - width) |>.map fun start =>
    xs
      |>.drop start
      |>.take width
      |>.sum
      |> Int64.ofInt
      |>.toFloat
      |> (· / width.toFloat)

private def oddAverages (xs : List Int) : List Float :=
  xs
    |>.filter (fun x => x.tmod 2 == 1)
    |> averages 3

/-- The third example pairs a one-based output index with three times the average. -/
def scaledOdd (xs : List Int) : List (Nat × Float) :=
  oddAverages xs
    |>.zipIdx 1
    |>.map fun (mean, i) => (i, mean * 3)

/-- The fourth example prints the index times 100 plus the truncated average. -/
def indexedOdd (xs : List Int) : List Int :=
  oddAverages xs
    |>.zipIdx 1
    |>.map fun (mean, i) => 100 * (i : Int) + (mean |>.toInt64 |>.toInt)

end LeanGen.Examples.SDR.SlidingWindow.Spec
