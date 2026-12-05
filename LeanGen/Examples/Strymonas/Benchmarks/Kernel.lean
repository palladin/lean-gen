import LeanGen.Cde.Notation

/-! Single-array kernels from `benchmarks/benchmark_abstract.ml` in the UInt32 backend. -/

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

def maps (B : Cde) (input : B.Arr UInt32) : B.Stm Unit UInt32 :=
  B.withAccumulator (B.u32 0) fun sum =>
    B.forArray input fun x =>
      let scaled := [1, 2, 3, 4, 5, 6, 7] |>.foldl (fun value k => value * B.u32 k) x
      sum += scaled

def filters (B : Cde) (input : B.Arr UInt32) : B.Stm Unit UInt32 :=
  B.withAccumulator (B.u32 0) fun sum =>
    B.forArray input fun x =>
      [1, 2, 3, 4, 5, 6, 7]
        |>.foldr (fun k body => B.if_ (B.gt x (B.u32 k)) body B.unit) (sum += x)

end LeanGen.Examples.Strymonas.Benchmarks.Kernel
