import LeanGen.Cde.Notation

/-! Direct bounded loops for the filtered squares and shared-producer zip examples. -/

set_option autoImplicit false

namespace LeanGen.Examples.Strymonas.Kernel

open scoped LeanGen.Cde

/-- At most 17 candidates suffice. Advance the source until ten squares pass its filter. -/
def ex2 (B : Cde) : B.Stm Unit UInt32 :=
  B.newRef (B.u32 1) fun next =>
    B.newRef (B.u32 0) fun kept =>
      B.withAccumulator (B.u32 0) fun sum =>
        let next := next |> B.weakenMut |> B.weakenMut
        let kept := B.weakenMut kept
        B.for_ (B.index 0) (B.index 17) fun _ =>
          B.if_ (B.equal (B.dref kept) (B.u32 10)) B.unit <|
            B.letL (B.dref next * B.dref next) fun square =>
              B.seq (next += B.u32 1) <|
                B.if_ (B.gt (B.modConst square 17) (B.u32 7))
                  (B.seq (kept += B.u32 1) (sum += square)) B.unit

/-- Scan ten values on the right. Advance the left cursor only for a matching pair. -/
def sameSt (B : Cde) : B.Stm Unit UInt32 :=
  B.newRef (B.u32 1) fun left =>
    B.newRef (B.u32 1) fun right =>
      B.withAccumulator (B.u32 0) fun sum =>
        let left := left |> B.weakenMut |> B.weakenMut
        let right := B.weakenMut right
        B.for_ (B.index 0) (B.index 10) fun _ =>
          B.letL (B.dref right) fun x =>
            B.seq (right += B.u32 1) <|
              B.if_ (B.equal (B.modConst x 3) (B.u32 0))
                (B.seq (sum += B.dref left + x) (left += B.u32 1)) B.unit

end LeanGen.Examples.Strymonas.Kernel
