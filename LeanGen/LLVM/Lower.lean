import LeanGen.LLVM.IR

/-! Specialize the word used for lengths and offsets before handing the declarations to
Lean's LLVM emitter. Native primitives retain their identities, operands and storage types. -/

set_option autoImplicit false

namespace LeanGen.LLVM
open Lean.IR

/-- Lean's emitter fixes `usize` at 64 bits. Use the actual target's integer type. -/
def SizeWidth.lowerType (w : SizeWidth) : IRType → IRType
  | .usize => match w with | .w32 => .uint32 | .w64 => .uint64
  | t => t

def SizeWidth.lowerParam (w : SizeWidth) (p : Param) : Param := { p with ty := w.lowerType p.ty }

/-- Preserve instruction order, both arms, join identities and the variables on every edge. -/
def SizeWidth.lowerBody (w : SizeWidth) : FnBody → FnBody
  | .vdecl x t e k => .vdecl x (w.lowerType t) e (w.lowerBody k)
  | .jdecl j ps b k => .jdecl j (ps.map w.lowerParam) (w.lowerBody b) (w.lowerBody k)
  | .case tid x .uint8 ⟨[.ctor info no, .default yes]⟩ =>
    .case tid x .uint8 #[.ctor info (w.lowerBody no), .default (w.lowerBody yes)]
  | b => b
termination_by b => sizeOf b

def Function.lower (f : Function) (w : SizeWidth) : Function :=
  match f.decl with
  | .fdecl n ps r b info =>
    { f with decl := .fdecl n (ps.map w.lowerParam) (w.lowerType r) (w.lowerBody b) info }
  | _ => f

def Program.lower (p : Program) (w : SizeWidth) : Program := p.map (·.lower w)

end LeanGen.LLVM
