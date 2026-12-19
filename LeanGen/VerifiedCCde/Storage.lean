import LeanGen.VerifiedCCde.Build

/-! Local records and fixed arrays use C objects with their natural LP64 layout. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde
open LeanCFrontend.Ast

namespace Storage

abbrev Path := List SubobjectStep
abbrev Stores := List (Path × Expr)

structure ObjectInit where
  ty : QualType
  stores : Stores

def embed (path : Path → Path) (stores : Stores) :=
  stores.map fun (p,e) => (path p,e)

def roundUp (n align : Nat) := (n + align - 1) / align * align

structure Fields where
  members : List Member
  extent : Nat
  align : Nat

def layout (cs : Array Composite) (i start : Nat) : List ObjectInit → Except String Fields
  | [] => pure ⟨[],start,1⟩
  | x :: xs => do
    let some a := LeanCFrontend.Check.alignOfTy .x86_64_linux (program #[] cs) x.ty.ty
      | throw "Unknown Cde object alignment"
    let some n := LeanCFrontend.Check.sizeOfTy .x86_64_linux (program #[] cs) x.ty.ty
      | throw "Incomplete Cde object type"
    let offset := roundUp start a
    let tail ← layout cs (i+1) (offset+n) xs
    let member : Member := { name := some s!"m{i}", type := x.ty, offset, align := a }
    return ⟨member :: tail.members,tail.extent,max a tail.align⟩

def Fields.record (fields : Fields) : Composite := {
  tag := none, isUnion := false, members := fields.members.toArray
  size := roundUp fields.extent fields.align, align := fields.align
  complete := true, hasFlexibleArray := false, packed := false }

deriving instance DecidableEq for Member, Composite

def recordId (cs : Array Composite) (c : Composite) :=
  cs.findIdx fun d => decide (d = c)

def recordTable (cs : Array Composite) (c : Composite) :=
  if recordId cs c == cs.size then cs.push c else cs

def recordStores (id i : Nat) : List ObjectInit → Stores
  | [] => []
  | x :: xs => embed (.member id i :: ·) x.stores ++ recordStores id (i+1) xs

def recordInit (fields : List ObjectInit) : Build ObjectInit := do
  let cs := (← get).composites
  let c := (← ofExcept (layout cs 0 0 fields)).record
  modify fun ctx => { ctx with composites := recordTable cs c }
  let id := recordId cs c
  return ⟨qual (.composite id), recordStores id 0 fields⟩

inductive Init where
  | object (x : ObjectInit)
  | fields (xs : List ObjectInit)

def Init.finish : Init → Build ObjectInit
  | .object x => pure x
  | .fields xs => recordInit xs

/-- A nested row already starts with a linear element index. -/
def rowPath (ty : QualType) (i : Nat) (path : Path) : Path :=
  match ty.ty, path with
  | .array _ (.fixed width), .element j :: rest => .element (i * width + j) :: rest
  | _, _ => .element i :: path

def rowStores (ty : QualType) (i : Nat) : List ObjectInit → Stores
  | [] => []
  | x :: xs => embed (rowPath ty i) x.stores ++ rowStores ty (i+1) xs

def arrayType (ty : QualType) (n : Nat) :=
  match ty.ty with
  | .array leaf (.fixed width) => qual (.array leaf (.fixed (n * width)))
  | _ => qual (.array ty (.fixed n))

/-- The compiler accepts one-dimensional arrays. Flatten fixed nested arrays
in row-major order, preserving the rest of each initializer path. -/
def arrayInit {n : Nat} (cells : Vector ObjectInit (n+1)) : Except String ObjectInit := do
  let ty := cells[0].ty
  unless cells.toArray.all (fun cell => decide (cell.ty = ty)) do
    throw "Cde array elements require matching C types"
  return ⟨arrayType ty (n+1), rowStores ty 0 cells.toArray.toList⟩

def initializers {σ : Cde.Region} {t : Cde.Ty} :
    Cde.Initializer (Exp σ) t → Build Init
  | @Cde.Initializer.value _ _ _ x => do
    let e ← x.run
    return .object ⟨e.ty, [([], e)]⟩
  | @Cde.Initializer.last _ _ _ _ x => do return .fields [← (← initializers x).finish]
  | @Cde.Initializer.cons _ _ _ _ _ _ _ x rest => do
    let head ← (← initializers x).finish
    let .fields tail ← initializers rest | throw "Invalid record initializer"
    return .fields (head :: tail)
  | .array xs => do
    let cells ← Vector.ofFnM fun i => do (← initializers (xs i)).finish
    return .object (← ofExcept (arrayInit cells))

/-- The frontend uses equal offsets within an initializer to recognize a replicated
GNU range designator. Each Cde element is a separate occurrence in layout order. -/
def occurrence (i : Nat) : Expr → Expr
  | .mk node ty cat pos => .mk node ty cat { pos with col := i + 1, offset := i + 1 }

def steps (i : Nat) : Stores → List InitStep
  | [] => []
  | (path,e) :: xs => .store path.toArray (occurrence i e) :: steps (i+1) xs

end Storage

def storage {σ : Cde.Region} {t : Cde.Ty} (init : Cde.Initializer (Exp σ) t) : Build Expr := do
  let obj ← (← Storage.initializers init).finish
  let x ← declare obj.ty (Storage.steps 0 obj.stores).toArray true
  return objectAddress x

end LeanGen.VerifiedCCde
