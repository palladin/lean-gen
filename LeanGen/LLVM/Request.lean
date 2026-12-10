import Lean.Data.Json
import LeanGen.LLVM.Validate

/-! Transport a kernel module to an LLVM-enabled Lean process when Lake uses the release
toolchain. The request contains data only. Reconstruct the same declarations in the worker. -/

set_option autoImplicit false
namespace LeanGen.LLVM.Request
open Lean (Name ToJson FromJson)
open Lean.IR (VarId JoinPointId Param IRType FnBody Arg CtorInfo DeclInfo)

deriving instance ToJson, FromJson for IRType, VarId, JoinPointId, CtorInfo, Lean.IR.LitVal,
  Arg, Lean.IR.Expr, Param, DeclInfo, Cde.IntType, Cde.Scalar, NativeType, Binary, Compare,
  Prim, Signature, SizeWidth, Target

/-- Only the six native statement forms can cross the process boundary. -/
inductive Body where
  | bind (x : VarId) (t : IRType) (e : Lean.IR.Expr) (next : Body)
  | join (j : JoinPointId) (ps : Array Param) (body next : Body)
  | branch (name : Name) (x : VarId) (info : CtorInfo) (no yes : Body)
  | jump (j : JoinPointId) (args : Array Arg)
  | ret (a : Arg)
  | unreachable
  deriving ToJson, FromJson

def Body.restore : Body → FnBody
  | .bind x t e k => .vdecl x t e k.restore
  | .join j ps b k => .jdecl j ps b.restore k.restore
  | .branch n x info no yes => .case n x .uint8 #[.ctor info no.restore, .default yes.restore]
  | .jump j xs => .jmp j xs
  | .ret a => .ret a
  | .unreachable => .unreachable

private def packBody (b : FnBody) : Except String { out : Body // out.restore = b } :=
  match b with
  | .vdecl x t e k => do
    let ⟨k', h⟩ ← packBody k
    return ⟨.bind x t e k', by simp only [Body.restore, h]⟩
  | .jdecl j ps b k => do
    let ⟨b', hb⟩ ← packBody b
    let ⟨k', hk⟩ ← packBody k
    return ⟨.join j ps b' k', by simp only [Body.restore, hb, hk]⟩
  | .case n x .uint8 ⟨[.ctor info no, .default yes]⟩ => do
    let ⟨no', hn⟩ ← packBody no
    let ⟨yes', hy⟩ ← packBody yes
    return ⟨.branch n x info no' yes', by simp only [Body.restore, hn, hy]⟩
  | .jmp j xs => pure ⟨.jump j xs, rfl⟩
  | .ret a => pure ⟨.ret a, rfl⟩
  | .unreachable => pure ⟨.unreachable, rfl⟩
  | _ => throw "Unsupported native statement"
termination_by sizeOf b

structure Definition where
  name : Name
  symbol : Name
  params : Array Param
  result : IRType
  body : Body
  info : DeclInfo
  signature : Signature
  primitives : Array Prim
  callees : List (Name × Signature)
  deriving ToJson, FromJson

def Definition.restore (d : Definition) : Function :=
  { decl := .fdecl d.name d.params d.result d.body.restore d.info
    signature := d.signature, primitives := d.primitives, callees := d.callees.foldl
      (init := {}) fun m (n,s) => m.insert n s }

structure Module where
  definitions : Array Definition
  target : Target
  dispatch : Array Name
  deriving ToJson, FromJson

def pack (p : Program) (target : Target) (symbol : Name → Name) (dispatch : Array Name) :
    Except String Module := do
  let ds ← p.mapM fun f => do
    let .fdecl n ps r b info := f.decl | throw "Expected a native function"
    return ⟨n, symbol n, ps, r, (← packBody b).val, info, f.signature, f.primitives, f.callees.toList⟩
  return ⟨ds, target, dispatch⟩

end LeanGen.LLVM.Request
