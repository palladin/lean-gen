/-! Plain Lean specifications for the byte codec in `rle.ml` and the group counts in `apples.ml`. -/

set_option autoImplicit false

namespace LeanGen.Examples.Strymonas.RunLengthEncoding.Spec

/-- Each true bit closes a run. A full block of 255 zeros emits a byte immediately. -/
def encode (bits : List Bool) : List UInt8 :=
  let rec go (zeros : Nat) : List Bool → List UInt8
    | [] => []
    | true :: rest => zeros.toUInt8 :: go 0 rest
    | false :: rest =>
      if zeros + 1 == 255 then 255 :: go 0 rest else go (zeros + 1) rest
  go 0 bits

/-- A byte below 255 supplies one terminating true bit after its zeros. -/
def decode (bytes : List UInt8) : List Bool :=
  bytes |>.flatMap fun b => List.replicate b.toNat false ++ (if b == 255 then [] else [true])

/-- Count adjacent equal values, including the final run. -/
def apples {α : Type} [BEq α] (xs : List α) : List (α × Nat) :=
  let rec go (value : α) (count : Nat) : List α → List (α × Nat)
    | [] => [(value, count)]
    | x :: rest =>
      if x == value then go value (count + 1) rest else (value, count) :: go x 1 rest
  match xs with
  | [] => []
  | x :: rest => go x 1 rest

end LeanGen.Examples.Strymonas.RunLengthEncoding.Spec
