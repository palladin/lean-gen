import LeanGen.CdeTop.Projection
import LeanGen.NativeABI
import LeanGen.VerifiedCCde.Operations
import LeanCFrontend.Check.Checker
import VerifiedCC.Compile.Pipeline
import VerifiedAsm.Program.Print

/-! The CdeTop interpretation produces a typed C translation unit. Its only machine
backend is the verified C compiler's x86-64 Linux pipeline. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde
open LeanCFrontend LeanCFrontend.Ast

structure Procedure (_ : List CdeTop.Param) (_ : Cde.Scalar) (_ : Option Cde.Scalar) where
  run : Build Unit

structure Function where
  name : String
  result : Cde.Scalar
  run : Build Unit

inductive Symbol (_ : List CdeTop.Param) (_ : Cde.Scalar) where
  | defined (fn : Function)
  | imported (name : String)

private def arrayParam (k : Cde.Scalar) (body : Cde.Dim → Expr → Build Unit) : Build Unit := do
  let size ← parameter word
  let data ← parameter (ptr (scalar k))
  let i := (← get).dimensions.size
  modify fun c => { c with dimensions := c.dimensions.push size }
  body (.param i) data

def applyCall {σ : Cde.Region} {r : Cde.Scalar} (name : String) (external : Bool)
    (ps : List CdeTop.Param) (args : Build (Array Expr)) : CdeTop.Call (Exp σ) r ps :=
  match ps with
  | [] => ⟨do
    let values ← args
    let ty := FunType.mk (scalar r) (values.toList.map (·.ty)) false true
    if external then requireFunction name ty
    snapshot (callExpr name ty values)⟩
  | .base _ :: qs => fun x => applyCall name external qs (do return (← args).push (← x.run))
  | .array _ :: qs => fun {n} x =>
    applyCall name external qs (do return ((← args).push (← dimension n)).push (← x.run))

abbrev target : CdeTop where
  toCde := backend
  Proc := Procedure
  Symbol := Symbol
  procBody x := ⟨x.run⟩
  argBase {k _ _ _} _ next := ⟨do
    let x ← parameter (scalar k)
    (next ⟨pure x⟩).run⟩
  argArray {k _} access _ := match access with
    | .read => fun {_ _} next => ⟨arrayParam k fun n p => (next (n := n) ⟨pure p⟩).run⟩
    | .write => fun body => ⟨arrayParam k fun n p => (body (n := n) (.here ⟨pure p⟩)).run⟩
  bindProc {_ r} _ name p := pure (.defined ⟨name, r, p.run⟩)
  call {ps _ _} f := match f with
    | .defined fn => applyCall fn.name false ps (pure #[])
    | .imported name => applyCall name true ps (pure #[])

private def variables : CdeTop.Link.Variables backend where
  input := ⟨throw "Unbound Cde argument"⟩
  address _ := ⟨throw "Unbound Cde local"⟩

private def bind : CdeTop.Link.Bind target := fun _ d p => pure (.defined ⟨d.name, d.result, p.run⟩)

/-- Procedure identity and scope are checked by the same CdeTop linker as in Lean. -/
abbrev top := CdeTop.Link.top target variables (@bind)

def procedure {ps : List CdeTop.Param} {r : Cde.Scalar} {w : Option Cde.Scalar}
    (name : String) (p : top.Proc ps r w) : Except String Function := do
  let args := match w with | none => ps | some k => ps ++ [.array k]
  CdeTop.Link.validate (fun _ => false) name args r p.describe
  return ⟨name, r, (p.lower {}).run⟩

/-- Only imports and record layouts cross a function boundary. -/
def addEntry (p : Ast.Program) (name : String) (result : QualType) (run : Build Unit) :
    Except String Ast.Program := do
  let (_, c) ← run { composites := p.composites }
  let ty := FunType.mk result (c.params.toList.map (·.incoming)) false true
  let body : FunctionBody := { params := c.params, locals := c.locals, body := c.block.stmt }
  let added := c.imports.filter fun d =>
    !p.functions.any (fun prev => prev.name == d.name && prev.body.isNone && prev.type.same d.type)
  return program ((p.functions ++ added).push (declaration name ty (some body))) c.composites

/-- Check every Cde export, including standalone and effectful kernels. Runtime
wrappers use `addEntry` directly and may define reserved symbols. -/
def addFunction (p : Ast.Program) (f : Function) : Except String Ast.Program :=
  addEntry p f.name (scalar f.result) fun s => do
    let (_, c) ← f.run s
    NativeABI.validateProcedure f.name (c.params.isEmpty && f.result == .i32)
    return ((), c)

def translate (functions : Array Function) : Except String Ast.Program :=
  functions.foldlM addFunction (program)

/-- Both the elaborated-tree type checker and the compiler's supported-fragment check
run before the tree is returned. The proofs are erased by Lean. -/
structure Checked where
  ast : Ast.Program
  typed : Check.checkWellTyped .x86_64_linux ast = .ok ()
  accepted : VerifiedCC.Compile.sourceCheck ast = .ok ()

def errorMessage : VerifiedCC.Compile.CompileError → String
  | .rejected rs => String.intercalate "\n" (rs.toList.map (·.render))
  | .internal pass msg => s!"{pass}: {msg}"

def check (p : Ast.Program) : Except String Checked :=
  match h : Check.checkWellTyped .x86_64_linux p with
  | .error e => .error (toString e)
  | .ok () => match a : VerifiedCC.Compile.sourceCheck p with
    | .error e => .error (errorMessage e)
    | .ok () => .ok ⟨p, h, a⟩

/-- Check the layout the C semantics will allocate, including the ABI's
increased alignment for large arrays. Cde locals are writable, nonvolatile
objects and must admit a placement in the target address space. -/
def localFits (cs : Array Composite) (v : LocalVar) : Bool :=
  let target := Target.x86_64_linux
  match VerifiedCC.C.objSize target cs v.type.ty with
  | none => false
  | some n =>
    let al := VerifiedCC.C.localAlign target cs v
    decide (0 < n ∧ 0 < al ∧ al + n ≤ VerifiedCC.C.Mem.addrBound ∧
      VerifiedCC.C.volRanges target cs n v.type = [] ∧ VerifiedCC.C.constObj v.type = false)

def localsFit (p : Ast.Program) : Bool :=
  p.functions.all fun f => match f.body with
    | none => true
    | some body => body.locals.all (localFits p.composites)

def compile (functions : Array Function) : Except String Checked := do
  let ast ← translate functions
  if localsFit ast then check ast
  else throw "A Cde local has an unsupported C storage layout"

def compileModule {α : Type} (m : top.Module α) [CdeTop.CheckExport top α] :
    Except String Checked := do
  let (_, entries) ← m.link
  compile (← entries.mapM fun e => match e.symbol.value with
    | .defined f => pure f
    | .imported name => throw s!"Cannot export imported symbol {name}")

/-- A standalone kernel is closed by construction. Only linked modules need a symbol table. -/
def kernel {ps : List CdeTop.Param} {r : Cde.Scalar} (name : String)
    (p : CdeTop.Kernel ps r) : Function :=
  ⟨name, r, (p target).run⟩

def compileKernel {ps : List CdeTop.Param} {r : Cde.Scalar} (name : String)
    (p : CdeTop.Kernel ps r) : Except String Checked :=
  compile #[kernel name p]

/-- Compile a procedure with ordinary inputs and a final writable array. -/
def compileWritable {ps : List CdeTop.Param} {k r : Cde.Scalar} (name : String)
    (p : (C : CdeTop) → C.Proc ps r (some k)) : Except String Checked := do
  compile #[← procedure name (p top)]

def compileMutArray {k r : Cde.Scalar} (name : String) (p : CdeTop.MutArrayKernel k r) :
    Except String Checked :=
  compileWritable name p.proc

def options : VerifiedCC.Compile.Opts where
  unitTag := "lean_gen"
  profile := .base
  codeModel := .pie
  optLevel := .O2

/-- The target object contains the checked assembly program and the matching Kraken model. -/
def Checked.object (p : Checked) :=
  VerifiedCC.Compile.compileObj options p.ast

def Checked.assembly (p : Checked) : Except String String := do
  let obj ← p.object.mapError errorMessage
  return obj.asm.print

end LeanGen.VerifiedCCde
