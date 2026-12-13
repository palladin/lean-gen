import Std.Data.TreeMap
import Std.Data.HashMap
import LeanGen.CdeTop.Link

/-! Native storage types, procedure signatures and local slots shared by the
two interpretations. The instruction type belongs to the selected target. -/

set_option autoImplicit false

namespace LeanGen.Cde

/-- Each scalar or pointer leaf of a local record occupies an aligned 64-bit slot.
Nested records occupy consecutive slots in declaration order. -/
def Ty.recordWords : Ty → Nat
  | .recordEnd => 0
  | .member _ t u => t.recordWords + u.recordWords
  | _ => 1

/-- Displacement in words from the start of the parent record. -/
def Field.wordOffset {s t : Ty} : Field s t → Nat
  | .here => 0
  | @Field.there _ head _ _ f => head.recordWords + f.wordOffset

end LeanGen.Cde

namespace LeanGen.Native

/-- Recover both the original output and its successful validation. -/
theorem verify_result {α : Type} {check : α → Except String Unit} {x y : α} :
    ((check x).map fun _ => x) = .ok y ↔ x = y ∧ check y = .ok () := by
  constructor
  · intro eq
    cases h : check x with
    | ok u =>
      rw [h] at eq
      obtain rfl := Except.ok.inj eq
      exact ⟨rfl, h⟩
    | error msg => rw [h] at eq; contradiction
  · rintro ⟨rfl, valid⟩
    rw [valid]
    rfl

inductive NativeType where
  | scalar (kind : Cde.Scalar)
  | size | flag | ptr | unit
  deriving BEq, Inhabited

def NativeType.bytes : NativeType → Nat
  | .scalar k => k.width / 8
  | .size | .ptr => 8
  | .flag => 1
  | .unit => 0

theorem NativeType.bytes_le_word (ty : NativeType) : ty.bytes ≤ 8 := by
  cases ty with
  | scalar k =>
    cases k with
    | int i => cases i <;> decide
    | _ => decide
  | _ => decide

def nativeType : Cde.Ty → NativeType
  | .scalar k => .scalar k
  | .ptr .. | .array .. | .member .. | .recordEnd => .ptr
  | .index | .fin _ => .size
  | .unit => .unit
  | .bool => .flag

/-- Unit of storage for a flattened initializer. Records use word slots. -/
def leafType : Cde.Ty → NativeType
  | .array _ t => leafType t
  | t => nativeType t

/-- Factors in the native array stride, including the number of slots per record. -/
def arrayDimensions : Cde.Ty → List Cde.Dim
  | .array n t => n :: arrayDimensions t
  | .member name t u => [.fixed (Cde.Ty.member name t u).recordWords]
  | .recordEnd => [.fixed 0]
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
  | add | sub | mul | udiv | sdiv | urem | srem | and | or | xor | shl | shr | sar

def Binary.ofBitOp {k : Cde.IntType} : Cde.BitOp k → Binary
  | .and => .and | .or => .or | .xor => .xor
  | .shl => .shl | .shr => .shr | .sar => .sar

inductive Comparison where
  | eq | below | above | atMost | lt | gt

end LeanGen.Native
