import Lean.Compiler.IR.Basic
import LeanGen.Cde

/-! The native kernel fragment of Lean IR. Scalar operations and raw memory accesses are full
applications of typed primitives. Control flow and variable binding use Lean IR directly. -/

set_option autoImplicit false

namespace LeanGen.LLVM
open Lean (Name)
open Lean.IR (VarId JoinPointId IRType FnBody Decl Arg Param)

/-- The native ABI distinguishes signed arguments even when their Lean IR types coincide. -/
inductive NativeType where
  | scalar (kind : Cde.Scalar)
  | size | flag | ptr | unit
  deriving BEq, Inhabited

def NativeType.ir : NativeType → IRType
  | .scalar (.int k) => match k with
    | .u8 | .i8 => .uint8
    | .u16 | .i16 => .uint16
    | .u32 | .i32 => .uint32
    | .u64 | .i64 => .uint64
  | .scalar .f32 => .float32
  | .scalar .f64 => .float
  | .size => .usize
  | .flag => .uint8
  | .ptr => .object
  | .unit => .void

/-- Every type in the native fragment is a nullary IR constructor. Its tag therefore
determines whether a declaration uses exactly the required Lean IR type. -/
def NativeType.matchesIR (a : NativeType) (t : IRType) : Bool := a.ir.ctorIdx == t.ctorIdx

theorem NativeType.matchesIR_iff (a : NativeType) (t : IRType) : a.matchesIR t = true ↔ a.ir = t := by
  simp only [matchesIR, beq_iff_eq]
  refine ⟨fun h => ?_, congrArg IRType.ctorIdx⟩
  cases a with
  | scalar k =>
    cases k with
    | int k => cases k <;> cases t <;> first | rfl | simp [ir, IRType.ctorIdx] at h
    | _ => cases t <;> first | rfl | simp [ir, IRType.ctorIdx] at h
  | _ => cases t <;> first | rfl | simp [ir, IRType.ctorIdx] at h

/-- Signed and unsigned words of the same width share a storage representation. -/
def NativeType.sameStorage (a b : NativeType) : Bool := a.matchesIR b.ir

theorem NativeType.sameStorage_iff (a b : NativeType) : a.sameStorage b = true ↔ a.ir = b.ir :=
  a.matchesIR_iff b.ir

/-- Width of native length arguments and pointer offsets in the target ABI. -/
inductive SizeWidth where
  | w32 | w64
  deriving BEq

def SizeWidth.bits : SizeWidth → Nat | .w32 => 32 | .w64 => 64
def SizeWidth.host : SizeWidth := if System.Platform.numBits == 32 then .w32 else .w64

def NativeType.width (w : SizeWidth) : NativeType → Nat
  | .scalar k => k.width | .size | .ptr => w.bits | .flag => 8 | .unit => 0

/-- The allocated byte extent must fit the target's signed pointer-index type. -/
def NativeType.allocationFits (element : NativeType) (w : SizeWidth) (count : Nat) : Bool :=
  let bytes := element.width w / 8
  bytes != 0 && count * bytes < 2 ^ (w.bits - 1)

/-- The kernel fragment admits only unsigned bit patterns in Lean IR numeric literals.
Floating literals are bitcasts of integer literals. -/
def literalFits (w : SizeWidth) (t : IRType) (n : Nat) : Bool :=
  match t with
  | .uint8 => n < 2 ^ 8 | .uint16 => n < 2 ^ 16 | .uint32 => n < 2 ^ 32
  | .uint64 => n < 2 ^ 64 | .usize => n < 2 ^ w.bits
  | _ => false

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

inductive Binary where
  | add | sub | mul | udiv | sdiv | urem | and | or
  | fadd | fsub | fmul | fdiv
  deriving BEq, Inhabited

inductive Compare where
  | eq | ult | ule | ugt | slt | sgt | oeq | olt | ogt
  deriving BEq, Inhabited

structure Signature where
  args : Array NativeType
  result : NativeType
  deriving BEq, Inhabited

inductive Prim where
  | binary (op : Binary) (ty : NativeType)
  | cmp (op : Compare) (ty : NativeType)
  | convert (src dst : NativeType)
  | bitsToFloat (dst : Cde.Scalar)
  | fneg (ty : NativeType)
  | alloc (element : NativeType) (count : Nat)
  | offset (element : NativeType)
  | load (ty : NativeType)
  | store (ty : NativeType)
  | abort
  deriving Inhabited

def Prim.result : Prim → NativeType
  | .binary _ t | .load t | .fneg t | .convert _ t => t
  | .bitsToFloat k => .scalar k
  | .cmp .. => .flag
  | .alloc .. | .offset .. => .ptr
  | .store .. | .abort => .unit

/-- Each primitive application has a globally unique Lean IR function ID in the linked module. -/
def primName (owner : Name) (i : Nat) := Name.num (`LeanGen.LLVM.primitive ++ owner) i

def primIndex? (owner : Name) : Name → Option Nat
  | .num ns i => if ns == `LeanGen.LLVM.primitive ++ owner then some i else none
  | _ => none

/-- A Lean IR definition together with the signatures of the native primitives and calls it uses. -/
structure Function where
  decl : Decl
  signature : Signature
  primitives : Array Prim
  callees : Lean.NameMap Signature := {}
  deriving Inhabited

abbrev Program := Array Function

structure BuildState where
  owner : Name := .anonymous
  nextVar : Nat := 0
  nextJoin : Nat := 0
  params : Array Param := #[]
  paramTypes : Array NativeType := #[]
  dimensions : Array VarId := #[]
  formals : Std.HashMap String VarId := {}
  primitives : Array Prim := #[]
  callees : Lean.NameMap Signature := {}
  instructions : FnBody → FnBody := id
  allocations : FnBody → FnBody := id

abbrev Build := StateT BuildState (Except String)

namespace Build
def freshVar : Build VarId :=
  modifyGet fun s => (⟨s.nextVar⟩, { s with nextVar := s.nextVar + 1 })

def freshJoin : Build JoinPointId :=
  modifyGet fun s => (⟨s.nextJoin⟩, { s with nextJoin := s.nextJoin + 1 })

def parameter (ty : NativeType) : Build VarId := do
  let v ← freshVar
  modify fun s => { s with params := s.params.push ⟨v, false, ty.ir⟩,
                           paramTypes := s.paramTypes.push ty }
  return v

def append (f : FnBody → FnBody) : Build Unit :=
  modify fun s => { s with instructions := s.instructions ∘ f }

def expression (ty : NativeType) (e : Lean.IR.Expr) : Build VarId := do
  let v ← freshVar
  append (.vdecl v ty.ir e)
  return v

def literal (ty : NativeType) (n : Nat) : Build VarId := expression ty (.lit (.num n))

def primitive (op : Prim) (args : Array VarId) : Build VarId := do
  let name ← modifyGet fun s => (primName s.owner s.primitives.size,
    { s with primitives := s.primitives.push op })
  let e := Lean.IR.Expr.fap name (args.map .var)
  if op matches .alloc .. then
    -- Lexical cells have a fixed footprint. Reserve each once per invocation, even inside a loop.
    let v ← freshVar
    modify fun s => { s with allocations := s.allocations ∘ .vdecl v .object e }
    return v
  expression op.result e

def call (name : Name) (signature : Signature) (args : Array VarId) : Build VarId := do
  modify fun s => { s with callees := s.callees.insert name signature }
  expression signature.result (.fap name (args.map .var))

/-- Capture the code of a branch, sharing the function's fresh IDs and entry allocations. -/
def block (action : Build FnBody) : Build FnBody := do
  let outer ← modifyGet fun s => (s.instructions, { s with instructions := id })
  let terminal ← action
  let inner ← modifyGet fun s => (s.instructions, { s with instructions := outer })
  return inner terminal

def branch (test : VarId) (yes no : FnBody) : FnBody :=
  .case ``Bool test .uint8 #[.ctor ⟨``Bool.false, 0, 0, 0, 0⟩ no, .default yes]

def choose (ty : NativeType) (test : VarId) (yes no : Build VarId) : Build VarId := do
  let join ← freshJoin
  let result ← freshVar
  let arm (action : Build VarId) := block do return .jmp join #[.var (← action)]
  let yesBody ← arm yes
  let noBody ← arm no
  append fun k => .jdecl join #[⟨result, false, ty.ir⟩] k (branch test yesBody noBody)
  return result

/-- Both returning arms transfer their computed operand to the same join parameter. -/
def choiceCode (j : JoinPointId) (result test : VarId) (ty : NativeType)
    (yes no : FnBody → FnBody) (a b : VarId) (k : FnBody) : FnBody :=
  .jdecl j #[⟨result, false, ty.ir⟩] k
    (branch test (yes (.jmp j #[.var a])) (no (.jmp j #[.var b])))

theorem choose_parts {s yesEnd noEnd : BuildState} {ty : NativeType} {test a b : VarId} {yes no : Build VarId}
    (left : yes.run { s with nextJoin := s.nextJoin + 1, nextVar := s.nextVar + 1, instructions := id } = .ok (a, yesEnd))
    (right : no.run { yesEnd with instructions := id } = .ok (b, noEnd)) :
    (choose ty test yes no).run s = .ok (⟨s.nextVar⟩, { noEnd with
      instructions := s.instructions ∘ choiceCode ⟨s.nextJoin⟩ ⟨s.nextVar⟩ test ty
        yesEnd.instructions noEnd.instructions a b }) := by
  simp [choose, freshJoin, freshVar, block, append, StateT.run, StateT.bind, StateT.pure, MonadStateOf.modifyGet,
    StateT.modifyGet, modifyGet, modify, pure, bind, Except.bind, Except.pure] at *
  rw [left]
  simp only
  rw [right]
  rfl

def ifThenElse (test : VarId) (yes no : Build Unit) : Build Unit := do
  let join ← freshJoin
  let arm (action : Build Unit) := block do action; return .jmp join #[]
  let yesBody ← arm yes
  let noBody ← arm no
  append fun k => .jdecl join #[] k (branch test yesBody noBody)

def check (test : VarId) : Build Unit := do
  let join ← freshJoin
  let fail ← block do
    let _ ← primitive .abort #[]
    return .unreachable
  append fun k => .jdecl join #[] k (branch test (.jmp join #[]) fail)

/-- A loop's carried values are the parameters of its header join point. -/
def loop (initial : Option VarId) (test : Option VarId → Build VarId)
    (step : Option VarId → Build (Option VarId)) : Build Unit := do
  let exitId ← freshJoin
  let header ← freshJoin
  let index ← initial.mapM fun _ => freshVar
  let args (v : Option VarId) := v.toList.toArray.map Arg.var
  let body ← block do
    let guard ← test index
    let iteration ← block do return .jmp header (args (← step index))
    return branch guard iteration (.jmp exitId #[])
  let params := index.toList.toArray.map fun v => (⟨v, false, .usize⟩ : Param)
  append fun k => .jdecl exitId #[] k (.jdecl header params body (.jmp header (args initial)))

/-- The two join points and both edges emitted for a Cde while loop. The condition's
instructions belong to the header and run again after each successful iteration. -/
def whileCode (exitId header : JoinPointId) (test body : FnBody → FnBody) (guard : VarId)
    (k : FnBody) : FnBody :=
  let head := test (branch guard (body (.jmp header #[])) (.jmp exitId #[]))
  .jdecl exitId #[] k (.jdecl header #[] head (.jmp header #[]))

/-- Recover the two compiled fragments from the ordinary loop builder, including their
hoisted allocations and shared supply of fresh variable, primitive, and join IDs. -/
theorem loop_none {s testEnd bodyEnd : BuildState} {test : Build VarId} {body : Build Arg}
    {guard : VarId} {value : Arg}
    (testRun : test.run { s with nextJoin := s.nextJoin + 2, instructions := id } = .ok (guard, testEnd))
    (bodyRun : body.run { testEnd with instructions := id } = .ok (value, bodyEnd)) :
    (loop none (fun _ => test) (fun _ => do let _ ← body; pure none)).run s =
      .ok ((), { bodyEnd with
        instructions := s.instructions ∘ whileCode ⟨s.nextJoin⟩ ⟨s.nextJoin + 1⟩
          testEnd.instructions bodyEnd.instructions guard }) := by
  simp [loop, freshJoin, freshVar, block, append, StateT.run, StateT.bind, StateT.pure,
    MonadStateOf.modifyGet, StateT.modifyGet, modifyGet, modify, pure, bind, Except.bind, Except.pure] at *
  rw [testRun]
  simp only
  rw [bodyRun]
  simp [whileCode, Function.comp_def]

/-- A counted loop takes its initial index and each subsequent index through the same
header parameter. The exit join carries no value. -/
def countedCode (exitId header : JoinPointId) (idx lo guard next : VarId)
    (test body : FnBody → FnBody) (k : FnBody) : FnBody :=
  let head := test (branch guard (body (.jmp header #[.var next])) (.jmp exitId #[]))
  .jdecl exitId #[] k (.jdecl header #[⟨idx, false, .usize⟩] head (.jmp header #[.var lo]))

theorem loop_some {s testEnd bodyEnd : BuildState} {test : Option VarId → Build VarId}
    {body : Option VarId → Build (Option VarId)} {lo guard next : VarId}
    (testRun : (test (some ⟨s.nextVar⟩)).run { s with
      nextJoin := s.nextJoin + 2, nextVar := s.nextVar + 1, instructions := id } = .ok (guard, testEnd))
    (bodyRun : (body (some ⟨s.nextVar⟩)).run { testEnd with instructions := id } = .ok (some next, bodyEnd)) :
    (loop (some lo) test body).run s = .ok ((), { bodyEnd with
      instructions := s.instructions ∘ countedCode ⟨s.nextJoin⟩ ⟨s.nextJoin+1⟩ ⟨s.nextVar⟩ lo guard next
        testEnd.instructions bodyEnd.instructions }) := by
  simp [loop, freshJoin, freshVar, block, append, StateT.run, StateT.bind, StateT.pure, MonadStateOf.modifyGet,
    StateT.modifyGet, modifyGet, modify, pure, bind, Functor.map, StateT.map, Except.bind, Except.pure] at *
  rw [testRun]
  simp only
  rw [bodyRun]
  simp [countedCode, Function.comp_def]

def finish (owner : Name) (result : NativeType) (value : VarId) (s : BuildState) : Function :=
  let body := s.allocations (s.instructions (.ret (.var value)))
  { decl := .fdecl owner s.params result.ir body
              { maxJp := s.nextJoin, maxVar := s.nextVar }
    signature := ⟨s.paramTypes, result⟩
    primitives := s.primitives
    callees := s.callees }

def function (name : String) (result : NativeType) (action : Build VarId) : Except String Function := do
  let owner := Name.mkSimple name
  let (value, s) ← action.run { owner }
  return finish owner result value s

end Build
end LeanGen.LLVM
