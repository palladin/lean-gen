import LeanGen.Kraken.WordArithmetic
import LeanGenX64.Preservation.Produce

/-! The word computed by each x86-64 binary operation before and after narrowing. -/

set_option autoImplicit false
namespace LeanGen.X64.Preservation

export LeanGen.Native (divU divS)

def binary (n : Nat) (op : Build.Binary) (x y : BitVec 64) : BitVec 64 :=
  match op with
  | .add => x + y
  | .sub => x - y
  | .mul => x * y
  | .udiv => divU x y
  | .sdiv => divS (extend n x) (extend n y)
  | .urem => x - divU x y * y
  | .srem => (extend n x).srem (extend n y)
  | .and => x &&& y
  | .or => x ||| y
  | .xor => x ^^^ y
  | .shl => x <<< (y.toNat % 64)
  | .shr => x.ushiftRight (y.toNat % 64)
  | .sar => x.sshiftRight (y.toNat % 64)

def binResult (ty : NativeType) (op : Build.Binary) (x y : UInt64) : UInt64 :=
  let n := ty.bytes*8
  .ofBitVec (narrow n (binary n op x.toBitVec y.toBitVec))

end LeanGen.X64.Preservation
