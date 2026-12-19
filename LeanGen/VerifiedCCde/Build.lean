import LeanGen.VerifiedCCde.Ast
import LeanCFrontend.Check.WellTyped

/-! Block-local declarations and sequencing for the verified C frontend. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde
open LeanCFrontend LeanCFrontend.Ast

def program (functions : Array FunctionDecl := #[]) (composites : Array Composite := #[]) :
    Program where
  target := Target.x86_64_linux.name
  composites
  functions
  globals := #[]
  strings := #[]
  enums := #[]

structure Block where
  names : Array String := #[]
  statements : Array Stmt := #[]

def Block.stmt (b : Block) := Stmt.block b.names b.statements

structure Context where
  params : Array Param := #[]
  dimensions : Array Expr := #[]
  locals : Array LocalVar := #[]
  block : Block := {}
  composites : Array Composite := #[]
  imports : Array FunctionDecl := #[]

abbrev Build := StateT Context (Except String)

structure Exp (_ : Cde.Region) (_ : Cde.Ty) where
  run : Build Expr

structure Stm (_ : Cde.Region) (_ : Cde.Ty) where
  run : Build Unit

def emit (s : Stmt) : Build Unit :=
  modify fun c => { c with block.statements := c.block.statements.push s }

/-- Keep declarations in the enclosing function table, with a separate lifetime per block. -/
def capture {α : Type} (action : Build α) : Build (α × Block) := do
  let outer := (← get).block
  modify fun c => { c with block := {} }
  let x ← action
  let block := (← get).block
  modify fun c => { c with block := outer }
  return (x, block)

def sizeof (ty : QualType) : Build Nat := do
  let some size := Check.sizeOfTy .x86_64_linux (program #[] (← get).composites) ty.ty
    | throw "Incomplete Cde object type"
  return size

def alignment (ty : QualType) : Build Nat := do
  let some a := Check.alignOfTy .x86_64_linux (program #[] (← get).composites) ty.ty
    | throw "Unknown Cde object alignment"
  return a

def parameter (ty : QualType) : Build Expr := do
  let v : LocalVar := { name := s!"a{(← get).params.size}", type := ty, align := ← alignment ty, loc }
  modify fun c => { c with params := c.params.push { var := v, incoming := ty } }
  return read (varExpr v)

def declare (ty : QualType) (steps : Array InitStep) (addressed := false) : Build Expr := do
  let v : LocalVar := {
    name := s!"v{(← get).locals.size}", type := ty
    align := ← alignment ty, loc, notRegisterable := addressed }
  modify fun c => { c with locals := c.locals.push v, block.names := c.block.names.push v.name }
  emit (.init v.name steps)
  return varExpr v

def snapshot (x : Expr) : Build Expr := do
  return read (← declare x.ty #[.store #[] x])

def requireFunction (name : String) (ty : FunType) : Build Unit := do
  unless (← get).imports.any (·.name == name) do
    modify fun c => { c with imports := c.imports.push (declaration name ty) }

/-- Faults use the same non-returning host contract as the Lean differential runner. -/
def ensure (test : Expr) : Build Unit := do
  let ty := FunType.mk (qual .void) [] false true
  requireFunction "abort" ty
  emit (.ite test .null (.expr (callExpr "abort" ty #[])))

def branch (p : Expr) (x y : Build Unit) : Build Unit := do
  let (_, yes) ← capture x
  let (_, no) ← capture y
  emit (.ite p yes.stmt no.stmt)

/-- By-value Cde operands are represented by unsigned bits, flags, or pointers. -/
def valueType (t : QualType) : Bool :=
  match t.ty with
  | .int k => match k with
    | .uchar | .ushort | .uint | .ulong | .int => decide (t = qual (.int k))
    | _ => false
  | .pointer elem => decide (t = ptr elem)
  | _ => false

/-- Prelude statements for either operand must stay inside the corresponding branch. -/
def choose (p : Expr) (x y : Build Expr) : Build Expr := do
  let (a, yes) ← capture x
  let (b, no) ← capture y
  if !(a.ty = b.ty && valueType a.ty) then
    throw "Cde conditional branches must have one by-value C type"
  if yes.statements.isEmpty && no.statements.isEmpty then
    return conditional p a b
  let dst ← declare a.ty #[]
  emit (.ite p (.block yes.names (yes.statements.push (assign dst a)))
    (.block no.names (no.statements.push (assign dst b))))
  return read dst

def dimension : Cde.Dim → Build Expr
  | .fixed n => do
    unless n < 2 ^ 64 do throw "Cde dimension exceeds the x86-64 size type"
    return literal n
  | .param i => do
    let some n := (← get).dimensions[i]? | throw s!"Unbound array dimension {i}"
    return n

def counted (lo hi : Build Expr) (body : Expr → Build Unit) : Build Unit := do
  let i ← declare word #[.store #[] (← lo)]
  let stop ← snapshot (← hi)
  let (_, loopBody) ← capture do
    body (read i)
    emit (assign i (arith .add (read i) (literal 1)))
  emit (.while (cmp .lt (read i) stop) loopBody.stmt)

/-- Re-evaluate the entire guard on each iteration, including any calls and checks. -/
def loop (guard : Build Expr) (body : Build Unit) : Build Unit := do
  let (p, test) ← capture guard
  let (_, step) ← capture body
  if test.statements.isEmpty then
    emit (.while p step.stmt)
  else
    let check := Stmt.ite p .null .break
    emit (.while (boolean true) (.block test.names ((test.statements.push check).push step.stmt)))

/-- Cde arrays use a pointer to the first element, including array fields. -/
def objectAddress (x : Expr) : Expr :=
  match x.ty.ty with
  | .array elem _ => value (ptr elem) (.conv .arrayDecay x false false)
  | _ => address x

def element (p i : Expr) : Build Expr := do
  let .pointer t := p.ty.ty | throw "Cde element access requires a pointer"
  return value p.ty (.ptrAdd p i (← sizeof t) false)

def stride : Cde.Ty → Except String Nat
  | .array (.fixed n) t => do return n * (← stride t)
  | .array (.param _) _ => throw "A nested array must have a fixed row size"
  | _ => pure 1

/-- Index the row-major layout used by the initializer. -/
def arrayElement (t : Cde.Ty) (p i : Expr) : Build Expr := do
  let n ← ofExcept (stride t)
  element p (if n == 1 then i else arith .mul i (literal n))

/-- An array already denotes a pointer to its first element. -/
def load (t : Cde.Ty) (p : Expr) : Build Expr := do
  match t with
  | .array .. | .member .. | .recordEnd => return p
  | _ => return read (← ofExcept (deref p))

def field (p : Expr) (i : Nat) : Build Expr := do
  let x ← ofExcept (deref p)
  let .composite id := x.ty.ty | throw "Cde field requires a record"
  let some c := (← get).composites[id]? | throw "Missing record layout"
  let some m := c.members[i]? | throw "Invalid record field"
  return objectAddress (lval m.type (.member x id i))

end LeanGen.VerifiedCCde
