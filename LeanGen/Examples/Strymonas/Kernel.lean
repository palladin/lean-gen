import LeanGen.Cde.Notation

/-! Direct bounded loops for the filtered squares and shared-producer zip examples. -/

set_option autoImplicit false

namespace LeanGen.Examples.Strymonas.Kernel

open scoped LeanGen.Cde

/-- At most 17 candidates suffice. Advance the source until ten squares pass its filter. -/
def ex2 (B : Cde) : B.Stm Unit UInt32 :=
  cde {
    let mut next : UInt32 := 1
    let mut kept : UInt32 := 0
    let mut sum : UInt32 := 0
    for _ in [:17] do
      unless kept == 10 do
        let square := next * next
        next += 1
        if square % 17 > 7 then
          kept += 1
          sum += square
    return sum
  }

/-- Scan ten values on the right. Advance the left cursor only for a matching pair. -/
def sameSt (B : Cde) : B.Stm Unit UInt32 :=
  cde {
    let mut left : UInt32 := 1
    let mut right : UInt32 := 1
    let mut sum : UInt32 := 0
    for _ in [:10] do
      let x := right
      right += 1
      if x % 3 == 0 then
        sum += left + x
        left += 1
    return sum
  }

end LeanGen.Examples.Strymonas.Kernel
