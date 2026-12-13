import LeanGenX64.Preservation.Produce


set_option autoImplicit false
namespace LeanGen.X64
namespace Preservation

open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)
open X64Cde (kernelOperations operand expressionAction statementAction resultAction)

variable {env : Dim.Env} {R S : Relation env} {g : World} {s u z : BuildState} {w : Words}
    {σ : Region} {t : Ty} {d : MachineData}

def divU (x y : BitVec 64) := if y == 0 then 0 else x / y
def divS (x y : BitVec 64) := if y == 0 then 0 else x.sdiv y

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

end Preservation
end LeanGen.X64
