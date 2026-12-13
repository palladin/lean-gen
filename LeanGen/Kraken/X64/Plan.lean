module

public import Lean.Data.Json

/-! Kraken's two instruction sets declare incompatible types at the root of the
Lean environment. A separate Lean executable imports the x86-64 model. The
x86-64 interpretation constructs these typed operations directly. The worker
expands them into Kraken instructions for both execution and printing. -/

set_option autoImplicit false

@[expose] public section

namespace LeanGen.X64

inductive Word where
  | arg0 | arg1 | arg2 | arg3 | arg4 | arg5 | arg6 | arg7
  | lhs | rhs | tmp | selector | payload | stack
  deriving Lean.ToJson, Lean.FromJson, BEq

inductive Size where
  | byte | half | word | double
  deriving Lean.ToJson, Lean.FromJson

inductive Comparison where
  | eq | below | above | atMost | lt | gt
  deriving Lean.ToJson, Lean.FromJson

inductive Step where
  | label (name : String)
  | enter (arity : Nat)
  | leave
  | ret
  | call (name : String) (arity : Nat)
  | jump (name : String)
  | branchZero (src : Word) (zero : Bool) (name : String)
  | branchAtLeast (name : String)
  | compare (cond : Comparison)
  | literal (dst : Word) (bits : Nat)
  | extend (dst : Word) (size : Size) (signed : Bool)
  | load (size : Size) (dst base : Word) (offset : Nat)
  | store (size : Size) (src base : Word) (offset : Nat)
  | offset (dst base : Word) (bytes : Int)
  | index (dst base idx : Word) (scale : Size)
  | addImm (subtract word32 : Bool) (value : Nat)
  | add32 | sub32 | mul32 | and32 | or32 | xor32
  | sub (dst src : Word)
  | mul (dst src : Word)
  | bitAnd | bitOr | bitXor | shl | shr | sar
  | udiv | sdiv | urem | srem
  deriving Lean.ToJson, Lean.FromJson

abbrev Plan := Array Step

local instance : Lean.ToJson UInt8 where
  toJson n := Lean.toJson n.toNat

local instance : Lean.FromJson UInt8 where
  fromJson? j := do
    let n : Nat ← Lean.fromJson? j
    if n ≥ 256 then throw "Invalid byte"
    return n.toUInt8

/-- A concrete System V call. Array arguments hold addresses in the byte buffer
starting at `bufferBase`. The top of the simulated stack is at 1 MiB. -/
structure Call where
  entry : String
  args : Array UInt64 := #[]
  bytes : Array UInt8 := #[]
  stackBytes : Nat := 4096
  fuel : Nat := 10000
  deriving Lean.ToJson, Lean.FromJson

def bufferBase : UInt64 := 0x1000

inductive Outcome where
  | returned (bits : UInt64) (bytes : Array UInt8)
  | aborted
  | outOfFuel
  deriving Lean.ToJson, Lean.FromJson, BEq, Repr

inductive Request where
  | render (plan : Plan)
  | execute (plan : Plan) (input : Call)
  deriving Lean.ToJson, Lean.FromJson

end LeanGen.X64
