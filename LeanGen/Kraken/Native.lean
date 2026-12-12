import Std.Data.TreeMap
import Std.Data.HashMap
import LeanGen.CdeTop.Link

/-! Native storage types, procedure signatures and local slots shared by the
two interpretations. The instruction type belongs to the selected target. -/

set_option autoImplicit false

namespace LeanGen.Native

inductive NativeType where
  | scalar (kind : Cde.Scalar)
  | size | flag | ptr | unit
  deriving BEq, Inhabited

def NativeType.bytes : NativeType → Nat
  | .scalar k => k.width / 8
  | .size | .ptr => 8
  | .flag => 1
  | .unit => 0

def nativeType : Cde.Ty → NativeType
  | .scalar k => .scalar k
  | .ptr .. | .array .. => .ptr
  | .index | .fin _ => .size
  | .unit => .unit
  | .bool => .flag

/-- Scalar or pointer storage at the leaves of a row-major array. -/
def leafType : Cde.Ty → NativeType
  | .array _ t => leafType t
  | t => nativeType t

/-- Array extents in the order multiplied by the native subscript lowering. -/
def arrayDimensions : Cde.Ty → List Cde.Dim
  | .array n t => n :: arrayDimensions t
  | _ => []

structure Signature where
  args : Array NativeType
  result : NativeType
  deriving BEq, Inhabited

structure Function (D : Type) where
  name : String
  signature : Signature
  code : List D
  callees : Array (String × Signature) := #[]

abbrev Module (D : Type) := Array (Function D)

variable {D : Type}

def Module.directives (fs : Module D) : List D := fs.toList.flatMap (·.code)

def Module.checkSignatures (fs : Module D) : Except String Unit := do
  let mut seen : Std.TreeMap String Signature := {}
  for f in fs do
    NativeABI.validateProcedure f.name (f.signature.args.isEmpty && f.signature.result == .scalar .i32)
    if seen.contains f.name then throw s!"Duplicate procedure '{f.name}'"
    for (name, sig) in f.callees do
      unless seen[name]? == some sig do throw s!"Missing or incompatible callee '{name}' in '{f.name}'"
    seen := seen.insert f.name f.signature

/-- Only external symbols need the platform prefix. Branch labels are local. -/
def symbol (s : String) : String := if System.Platform.isOSX then "_" ++ s else s

/-- Both targets use the host object format and a non-executable stack on Linux. -/
def assemblyFile (exports : List String) (body : String) : String :=
  let globals := exports.map fun s => ".globl " ++ symbol s
  let footer := if System.Platform.isLinux then [".section .note.GNU-stack,\"\",%progbits"] else []
  String.intercalate "\n" ([".text"] ++ globals ++ [body] ++ footer ++ [""])

/-- All live values survive calls and branches. A local address is recomputed from
the fixed frame base and cannot outlive its region. -/
inductive Slot where
  | literal (bits : Nat)
  | stack (offset : Nat)
  | address (offset : Nat)
  deriving Inhabited

structure BuildState (D : Type) where
  name : String
  code : Array D := #[]
  size : Nat := 0
  nextLabel : Nat := 0
  dimensions : Array Slot := #[]
  formals : Std.HashMap String Slot := {}
  params : Array NativeType := #[]
  callees : Array (String × Signature) := #[]

abbrev Build (D : Type) := StateT (BuildState D) (Except String)

inductive Binary where
  | add | sub | mul | udiv | sdiv | urem | and | or | xor

inductive Comparison where
  | eq | below | above | atMost | lt | gt

end LeanGen.Native
