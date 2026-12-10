import LeanGen.LLVM.BodyAction
import LeanGen.CdeTop.Projection
import LeanGen.LLVM.Emit

/-! Native tagless-final backend. Kernels lower to Lean IR with explicit join points and
scalar/memory primitives. Array parameters retain the length-and-pointer calling convention. -/
set_option autoImplicit false

namespace LeanGen.LLVMCde
open LLVM (Build NativeType Binary Compare)
open Lean.IR (VarId Arg)

private structure Value (_ : Cde.Region) (_ : Cde.Ty) where
  run : Build VarId

private structure Statement (_ : Cde.Region) (_ : Cde.Ty) where
  run : Build Arg

private def bin (t : NativeType) (op : Binary) (a b : VarId) :=
  Build.primitive (.binary op t) #[a, b]

private def cmp (t : NativeType) (op : Compare) (a b : VarId) :=
  Build.primitive (.cmp op t) #[a, b]

def dimension : Cde.Dim → Build VarId
  | .fixed n => Build.literal .size n
  | .param slot => do
    let some v := (← get).dimensions[slot]? | throw s!"Unbound procedure dimension {slot}"
    return v

/-- Only the nonzero branch contains a division or remainder instruction. -/
def quotient (t : NativeType) (op : Binary) (a b : VarId) (zeroResult : VarId) : Build VarId := do
  let zero ← Build.literal t 0
  let empty ← cmp t .eq b zero
  Build.choose t empty (pure zeroResult) do
    if let .scalar (.int k) := t then
      if k.isSigned then
        let min ← Build.literal t (2 ^ (k.width - 1))
        let negOne ← Build.literal t (2 ^ k.width - 1)
        let overflow ← bin .flag .and (← cmp t .eq a min) (← cmp t .eq b negOne)
        return ← Build.choose t overflow (pure min) (bin t op a b)
    bin t op a b

private def numeric {σ : Cde.Region} (k : Cde.Scalar) : Cde.Num (Value σ) k :=
  let t := NativeType.scalar k
  let int := k.intType?
  let signed := int.any (·.isSigned)
  let arith (i f : Binary) (x y : Value σ (.scalar k)) : Value σ (.scalar k) :=
    ⟨do bin t (if int.isSome then i else f) (← x.run) (← y.run)⟩
  let compare (u s f : Compare) (x y : Value σ (.scalar k)) : Value σ .bool :=
    ⟨do cmp t (if int.isNone then f else if signed then s else u) (← x.run) (← y.run)⟩
  { lit := fun x => ⟨do
      if int.isSome then return ← Build.literal t (k.toBits x)
      let bits ← Build.literal (.scalar (if k == .f32 then .u32 else .u64)) (k.toBits x)
      Build.primitive (.bitsToFloat k) #[bits]⟩
    add := arith .add .fadd
    sub := arith .sub .fsub
    mul := arith .mul .fmul
    neg := fun x => ⟨do
      let v ← x.run
      if int.isNone then return ← Build.primitive (.fneg t) #[v]
      bin t .sub (← Build.literal t 0) v⟩
    div := fun x y => ⟨do
      let a ← x.run
      let b ← y.run
      if int.isNone then return ← bin t .fdiv a b
      quotient t (if signed then .sdiv else .udiv) a b (← Build.literal t 0)⟩
    equal := compare .eq .eq .oeq
    lt := compare .ult .slt .olt
    gt := compare .ugt .sgt .ogt }

def bounded (multiply : Bool) (a b limit : VarId) (policy : Cde.SizeOverflow) : Build VarId := do
  let ok ← if multiply then do
    let zero ← Build.literal .size 0
    let bZero ← cmp .size .eq b zero
    let maxA ← quotient .size .udiv limit b zero
    bin .flag .or bZero (← cmp .size .ule a maxA)
  else do
    let aFits ← cmp .size .ule a limit
    let remaining ← bin .size .sub limit a
    bin .flag .and aFits (← cmp .size .ule b remaining)
  let result := bin .size (if multiply then .mul else .add) a b
  match policy with
  | .clamp => Build.choose .size ok result (pure limit)
  | .reject => do Build.check ok; result

private def sizes {σ : Cde.Region} : Cde.SizeOps (Value σ) where
  add x y lim p := ⟨do bounded false (← x.run) (← y.run) (← lim.run) p⟩
  mul x y lim p := ⟨do bounded true (← x.run) (← y.run) (← lim.run) p⟩
  distance x y := ⟨do
    let a ← x.run
    let b ← y.run
    Build.check (← cmp .size .ule a b)
    bin .size .sub b a⟩
  div x y := ⟨do quotient .size .udiv (← x.run) (← y.run) (← Build.literal .size 0)⟩
  mod x y := ⟨do
    let a ← x.run
    quotient .size .urem a (← y.run) a⟩
  lt x y := ⟨do cmp .size .ult (← x.run) (← y.run)⟩
  equal x y := ⟨do cmp .size .eq (← x.run) (← y.run)⟩
  ofByte x := ⟨do Build.primitive (.convert (.scalar .u8) .size) #[← x.run]⟩
  toUInt64 x := ⟨do Build.primitive (.convert .size (.scalar .u64)) #[← x.run]⟩

/-- A row is a pointer to its first leaf, including when its logical width is zero. -/
def element (t : Cde.Ty) (base index : VarId) : Build VarId := do
  let offset ← (LLVM.arrayDimensions t).foldlM (fun acc dim => do bin .size .mul acc (← dimension dim)) index
  Build.primitive (.offset (LLVM.leafType t)) #[base, offset]

def read (t : Cde.Ty) (p : VarId) : Build VarId := do
  if t matches .array .. then return p
  Build.primitive (.load (LLVM.nativeType t)) #[p]

private def flatten {σ : Cde.Region} {t : Cde.Ty} :
    Cde.Initializer (Value σ) t → Build (Array VarId)
  | @Cde.Initializer.value _ _ _ x => do return #[← x.run]
  | .array xs => do return (← Vector.ofFnM fun i => flatten (xs i)).toArray.flatten

/-- The body computes the next carried index after its memory effects. -/
def countedStep (idx : VarId) (body : Build Arg) : Build VarId := do
  let _ ← body
  bin .size .add idx (← Build.literal .size 1)

/-- The register-level loop shared by bounded and finite-dimensional iteration. -/
def countedRegisters (lo hi : VarId) (body : VarId → Build Arg) : Build Arg := do
  Build.loop (some lo) (fun i => cmp .size .ult (i.getD lo) hi) fun i => do
    let idx := i.getD lo
    return some (← countedStep idx (body idx))
  return .erased

private def counted {σ : Cde.Region} {t : Cde.Ty} (lo hi : VarId)
    (body : Value σ t → Statement σ .unit) : Build Arg :=
  countedRegisters lo hi (fun idx => (body ⟨pure idx⟩).run)

/-- Copy the initializer operands in row-major order into their reserved local allocation. -/
def initializeCells (ty : NativeType) (p : VarId) (values : Array VarId) : Build Unit :=
  ForIn.forIn values.zipIdx () fun (v,i) _ => do
    let addr ← Build.primitive (.offset ty) #[p, ← Build.literal .size i]
    let _ ← Build.primitive (.store ty) #[addr,v]
    return .yield ()

private def writeValue (t : Cde.Ty) (address value : Build VarId) : Build Arg := do
  let dest ← address
  let _ ← Build.primitive (.store (LLVM.nativeType t)) #[dest, ← value]
  return .erased

private abbrev emitter : Cde where
  Exp := Value
  Stm := Statement
  num k {_} := numeric k
  sizeOps {_} := sizes
  convert src dst x := ⟨do Build.primitive (.convert (.scalar src) (.scalar dst)) #[← x.run]⟩
  modConst x n _ := ⟨do bin (.scalar .u32) .urem (← x.run) (← Build.literal (.scalar .u32) n.toNat)⟩
  logAnd x y := ⟨do bin (.scalar .u32) .and (← x.run) (← y.run)⟩
  and x y := ⟨do Build.choose .flag (← x.run) y.run (Build.literal .flag 0)⟩
  or x y := ⟨do Build.choose .flag (← x.run) (Build.literal .flag 1) y.run⟩
  cond {_ t} _ p x y := ⟨do Build.choose (LLVM.nativeType t) (← p.run) x.run y.run⟩
  check p x := ⟨do Build.check (← p.run); x.run⟩
  dim n := ⟨dimension n⟩
  fin i := ⟨dimension (.fixed i.val)⟩
  checkFin n i := ⟨do
    let v ← i.run
    Build.check (← cmp .size .ult v (← dimension n))
    return v⟩
  forFin n body := ⟨do counted (← Build.literal .size 0) (← dimension n) body⟩
  arrayGet' {_ _ t} a i := ⟨do read t (← element t (← a.run) (← i.run))⟩
  arraySet {_ _ t} _ xs i x := ⟨writeValue t (do element t (← xs.pointer.run) (← i.run)) x.run⟩
  borrow p := ⟨p.run⟩
  load {_ t _} _ p := ⟨do read t (← p.run)⟩
  store {_ t _} _ _ p x := ⟨writeValue t p.run x.run⟩
  elementAddr {_ t _ _} p i := ⟨do element t (← p.run) (← i.run)⟩
  unit := ⟨pure .erased⟩
  seq p q := ⟨do let _ ← p.run; q.run⟩
  if_ p x y := ⟨do
    Build.ifThenElse (← p.run) (discard x.run) (discard y.run)
    return .erased⟩
  letL x body := ⟨do let v ← x.run; (body ⟨pure v⟩).run⟩
  newRef {_ t _} _ _ _ init body := ⟨do
    let v ← init.run
    let p ← Build.primitive (.alloc (LLVM.nativeType t) 1) #[]
    let _ ← Build.primitive (.store (LLVM.nativeType t)) #[p, v]
    (body ⟨pure p⟩).run⟩
  newArray {_ t _ _} _ _ _ _ init body := ⟨do
    let values ← flatten init
    let p ← Build.primitive (.alloc (LLVM.leafType t) values.size) #[]
    initializeCells (LLVM.leafType t) p values
    (body ⟨pure p⟩).run⟩
  weaken x := ⟨x.run⟩
  for_ lo hi body := ⟨do counted (← lo.run) (← hi.run) body⟩
  while_ p body := ⟨do
    Build.loop none (fun _ => p.run) fun _ => do
      let _ ← body.run
      return none
    return .erased⟩
  ret x := ⟨do return .var (← x.run)⟩

private def variables : CdeTop.Link.Variables emitter where
  input := ⟨throw "Unbound kernel variable"⟩
  address _ := ⟨throw "Unbound kernel address"⟩

abbrev backend := CdeTop.Link.backend emitter variables
abbrev Exp := backend.Exp
abbrev Stm := backend.Stm
abbrev ArrayArg (slot : Nat) (t : Cde.Ty) := Exp .closed (.array (.param slot) t)

/-- The SSA-building action underlying a linked expression at this binder depth. -/
def lowerExpression {σ : Cde.Region} {t : Cde.Ty} (e : Exp σ t) (scope : CdeTop.Link.Scope) : Build VarId :=
  (e.lower scope).run

/-- The expression seen by a procedure body for an existing SSA parameter. -/
def boundVariable {σ : Cde.Region} {t : Cde.Ty} (level : Nat) (v : VarId) : Exp σ t :=
  CdeTop.Link.bound level (⟨pure v⟩ : Value σ t)

private def external {σ : Cde.Region} {t : Cde.Ty} (key : String) (value : Build VarId) : Exp σ t :=
  CdeTop.Link.external key (⟨value⟩ : Value σ t)

private def formal (key : String) : Build VarId := do
  let some v := (← get).formals[key]? | throw s!"Unbound kernel argument {key}"
  return v

private def inputArg {σ : Cde.Region} {t : Cde.Ty} (slot : Nat) (key : String) :
    Exp σ (.array (.param slot) t) := external key (formal key)

private def result (action : Build Arg) : Build VarId := do
  let .var v ← action | throw "Missing scalar result"
  return v

private structure Buffer where
  data : String
  size : String
  element : Cde.Ty
  flat : Bool := false

private def Buffer.capacity (b : Buffer) := if b.flat then b.size ++ "_capacity" else b.size

/-- Dimensions referenced by a buffer's element type. Flat buffers pass their inline
extents separately, while pointers still refer to the full extent of their pointee. -/
private def bufferDimensions (flat : Bool) : Cde.Ty → List Cde.Dim
  | .array d t => if flat then bufferDimensions true t else d :: bufferDimensions false t
  | .ptr t _ => bufferDimensions false t
  | _ => []

private def capacityCheck (capacity : VarId) (dims : List VarId) : Build Unit := do
  let zero ← Build.literal .size 0
  let mut available := capacity
  let mut empty ← Build.literal .flag 0
  for d in dims do
    empty ← bin .flag .or empty (← cmp .size .eq d zero)
    available ← quotient .size .udiv available d zero
  let positive ← cmp .size .ult zero available
  Build.check (← bin .flag .or empty positive)

private def rawFunction {σ : Cde.Region} {t : Cde.Ty} (name : String) (buffers : List Buffer)
    (indices : List String) (program : Stm σ t) (prepare : Build Unit := pure ()) :
    Except String LLVM.Function := do
  NativeABI.validateProcedure name false
  let flat := buffers.filter (·.flat)
  let shapes := flat.map (·.size) ++ indices
  let sizes := buffers.map fun b => (b.capacity, NativeType.size)
  let ptrs := buffers.map fun b => (b.data, NativeType.ptr)
  let extra := shapes.map fun key => (key, NativeType.size)
  -- The public row-pointer ABI puts size arguments first when an address depends on a later extent.
  let later := buffers.zipIdx.any fun (b, i) => (bufferDimensions b.flat b.element).any fun
    | .param k => k > i || (buffers[k]?.any (·.flat))
    | .fixed _ => false
  let params := if later then sizes ++ extra ++ ptrs
    else (sizes.zip ptrs).flatMap (fun (n, p) => [n, p]) ++ extra
  Build.function name (LLVM.nativeType t) do
    for (key, ty) in params do
      let v ← Build.parameter ty
      modify fun s => { s with formals := s.formals.insert key v }
    let dims ← (buffers.map (·.size) ++ indices).mapM formal
    modify fun s => { s with dimensions := dims.toArray }
    for b in buffers do
      for d in bufferDimensions false b.element do
        if let .param i := d then
          unless i < dims.length do throw s!"Unbound procedure dimension {i}"
    for b in flat do
      capacityCheck (← formal b.capacity) ((← formal b.size) :: (← (LLVM.arrayDimensions b.element).mapM dimension))
    prepare
    result (program.lower {}).run

/-- Bind one read-only array and lower its body at the declared scalar result type. -/
def compileArray (element result : Cde.Scalar) (name : String)
    (program : ArrayArg 0 (.scalar element) → Stm .closed (.scalar result)) : Except String LLVM.Function :=
  rawFunction name [⟨"input", "n", .scalar element, false⟩] [] (program (inputArg 0 "input"))

private def indexNames (count : Nat) := Vector.ofFn fun i : Fin count => s!"arg{i.val}"

private def indexArgs {σ : Cde.Region} {count : Nat} (names : Vector String count) : Vector (Exp σ .index) count :=
  names.map fun key => external key (formal key)

def compileIndexedArray (element result : Cde.Scalar) {count : Nat} (name : String)
    (program : ArrayArg 0 (.scalar element) → Vector (Exp .closed .index) count →
      Stm .closed (.scalar result)) : Except String LLVM.Function :=
  let keys := indexNames count
  rawFunction name [⟨"input", "n", .scalar element, false⟩] keys.toList
    (program (inputArg 0 "input") (indexArgs keys))

inductive MatrixShape where
  | fixed (rows cols : Nat)
  | dynamic

def MatrixShape.rows : MatrixShape → Cde.Dim
  | .fixed r _ => .fixed r | .dynamic => .param 1

def MatrixShape.cols : MatrixShape → Cde.Dim
  | .fixed _ c => .fixed c | .dynamic => .param 2

def MatrixShape.indexCount : MatrixShape → Nat
  | .fixed .. => 2 | .dynamic => 4

abbrev MatrixKernel (C : Cde) (shape : MatrixShape) (element result : Cde.Scalar) :=
  C.Exp .closed (.array shape.rows (.array shape.cols (.scalar element))) →
    C.Exp .closed (.fin shape.rows) → C.Exp .closed (.fin shape.cols) → C.Stm .closed (.scalar result)

/-- Establish flat-buffer capacity and both coordinate bounds on entry. -/
def compileMatrix (element result : Cde.Scalar) (shape : MatrixShape) (name : String)
    (kernel : MatrixKernel backend shape element result) : Except String LLVM.Function :=
  let keys := (match shape with | .fixed .. => [] | .dynamic => ["rows", "cols"]) ++ ["row", "col"]
  rawFunction name [⟨"input", "n", .scalar element, false⟩] keys
    (kernel (external "input" (formal "input")) (external "row" (formal "row"))
      (external "col" (formal "col"))) do
    let rows ← dimension shape.rows
    let cols ← dimension shape.cols
    capacityCheck (← formal "n") [rows, cols]
    Build.check (← cmp .size .ult (← formal "row") rows)
    Build.check (← cmp .size .ult (← formal "col") cols)

private def compileTwo {σ : Cde.Region} {α β γ : Cde.Ty} (name : String)
    (program : Exp σ (.array (.param 0) α) → Exp σ (.array (.param 1) β) → Stm σ γ)
    (indices : List String := []) : Except String LLVM.Function :=
  let needsFlat (slot : Nat) (t : Cde.Ty) := (LLVM.arrayDimensions t).any fun
    | .fixed n => n == 0
    | .param k => k > slot
  let flat := needsFlat 0 α || needsFlat 1 β
  let buffers := [⟨"left", "nl", α, flat && (α matches .array ..)⟩,
                  ⟨"right", "nr", β, flat && (β matches .array ..)⟩]
  rawFunction name buffers indices (program (inputArg 0 "left") (inputArg 1 "right"))

def compileArrays (left right result : Cde.Scalar) (name : String)
    (program : ArrayArg 0 (.scalar left) → ArrayArg 1 (.scalar right) → Stm .closed (.scalar result)) : Except String LLVM.Function :=
  compileTwo name program

/-- Two raw buffers and size arguments share the caller storage required by pointer elements. -/
abbrev IndexedArraysKernel (α β : Cde.Ty) (result : Cde.Scalar) (count : Nat)
    (σ : Cde.Region := α.inputScope β.inputScope) :=
  Exp σ (.array (.param 0) α) → Exp σ (.array (.param 1) β) →
    Vector (Exp σ .index) count → Stm σ (.scalar result)

def compileIndexedArrays {σ : Cde.Region} {α β : Cde.Ty} [Cde.IsBase α] [Cde.IsBase β] {result : Cde.Scalar}
    {count : Nat} (name : String) (program : IndexedArraysKernel α β result count σ) : Except String LLVM.Function :=
  let keys := indexNames count
  compileTwo name (fun a b => program a b (indexArgs keys)) keys.toList

def compilePair {α : Cde.Ty} [Cde.IsBase α] (name : String) (program : Cde.PairKernel α) : Except String LLVM.Function :=
  compileTwo name (program backend)

private structure Procedure (_ : List CdeTop.Param) (_ : Cde.Scalar) where
  run : Build VarId

private structure Symbol (_ : List CdeTop.Param) (_ : Cde.Scalar) where
  function : LLVM.Function

private def bindFunction {ps : List CdeTop.Param} {r : Cde.Scalar} (name : String)
    (body : Procedure ps r) : Except String (Symbol ps r) := do
  return ⟨← Build.function name (.scalar r) body.run⟩

/-- Accumulate the ABI operands in evaluation order. Each array contributes a length
and an address, and argument evaluation finishes before the named call. -/
def applyCall {σ : Cde.Region} {r : Cde.Scalar} (f : LLVM.Function) (params : List CdeTop.Param)
    (args : Build (Array VarId)) : CdeTop.Call (Value σ) r params :=
  match params with
  | [] => ⟨args >>= Build.call f.decl.name f.signature⟩
  | .base _ :: ps => fun x => applyCall f ps (do return (← args).push (← x.run))
  | .array _ :: ps => fun {n} x => applyCall f ps (do return ((← args).push (← dimension n)).push (← x.run))

private abbrev target : CdeTop where
  toCde := emitter
  Proc := Procedure
  Symbol := Symbol
  procBody stmt := ⟨result stmt.run⟩
  argBase {k _ _} _ next := ⟨do
    let v ← Build.parameter (.scalar k)
    (next ⟨pure v⟩).run⟩
  argArray _ next := ⟨do
    let length ← Build.parameter .size
    let ptr ← Build.parameter .ptr
    let slot := (← get).dimensions.size
    modify fun s => { s with dimensions := s.dimensions.push length }
    (next (n := .param slot) ⟨pure ptr⟩).run⟩
  bindProc _ name p := bindFunction name p
  call {ps _ _} f := applyCall f.function ps (pure #[])

abbrev top := CdeTop.Link.top target variables fun _ defn p => bindFunction defn.name p
abbrev Proc := top.Proc

/-- The compiler artifact contains Lean IR definitions before any text serialization. -/
def compileModule {α : Type} (program : top.Module α) [CdeTop.CheckExport top α] :
    Except String LLVM.Program := do
  let (_, entries) ← program.link
  return entries.map (·.symbol.value.function)

/-- Compile a uniform standalone kernel through the ordinary named-module linker. -/
def compileKernel {ps : List CdeTop.Param} {r : Cde.Scalar} (name : String)
    (kernel : CdeTop.Kernel ps r) : Except String LLVM.Program :=
  compileModule (kernel.define name top)

/-- The SSA-building action of a standalone procedure, including its parameter binders. -/
def lowerProcedure {ps : List CdeTop.Param} {r : Cde.Scalar} (proc : Proc ps r) : Build VarId :=
  (proc.lower {}).run

/-- The kernel's SSA-building action directly on the native operations. -/
def kernelBody {ps : List CdeTop.Param} {r : Cde.Scalar} (p : CdeTop.Kernel ps r) : Build VarId :=
  (p target).run

/-- The operations applied by the native compiler after linking. -/
abbrev kernelOperations := target.toOperations

/-- The declaration selected by a native procedure reference. -/
def symbolFunction {ps : List CdeTop.Param} {r : Cde.Scalar} (sym : kernelOperations.Symbol ps r) := sym.function

/-- Native declaration carried by a checked module binding. -/
def linkedFunction {ps : List CdeTop.Param} {r : Cde.Scalar} (sym : top.Symbol ps r) := symbolFunction sym.value

theorem checked_binding {ps : List CdeTop.Param} {r : Cde.Scalar} {scope : Array (CdeTop.Entry top.Symbol)}
    {name : String} {p : top.Proc ps r} {f : top.Symbol ps r} (h : top.bindProc scope name p = .ok f) :
    CdeTop.Link.validate (CdeTop.Link.contains scope) name ps r p.describe = .ok () ∧
      f.definition = ⟨name,ps,r,p.describe {}⟩ :=
  ⟨CdeTop.Link.validate_of_bind (C := target) (interpret := fun _ defn proc => bindFunction defn.name proc) h,
    CdeTop.Link.definition_of_bind (C := target) (scope := scope)
      (interpret := fun _ defn proc => bindFunction defn.name proc) h⟩

theorem entries_of_compileModule {α : Type} (m : top.Module α) [CdeTop.CheckExport top α] {ir : LLVM.Program}
    (compiled : compileModule m = .ok ir) : ∃ value entries,
    m.linkWith @top.bindProc = .ok (value,entries) ∧ ir = entries.map (fun e => linkedFunction e.symbol) := by
  obtain ⟨⟨value,entries⟩,linked,out⟩ := CdeTop.exists_of_bind_eq_ok compiled
  obtain ⟨⟨v,all⟩,built,result⟩ := CdeTop.exists_of_bind_eq_ok linked
  obtain ⟨_,_,eq⟩ := CdeTop.exists_of_bind_eq_ok result
  cases eq
  cases out
  exact ⟨_,_,built,rfl⟩

def register {σ : Cde.Region} {t : Cde.Ty} (v : VarId) : kernelOperations.Exp σ t := ⟨pure v⟩

def expressionAction {σ : Cde.Region} {t : Cde.Ty} (e : kernelOperations.Exp σ t) := e.run

/-- The row-major SSA operands computed by an initializer before its local storage is written. -/
def initializerAction {σ : Cde.Region} {t : Cde.Ty} (i : Cde.Initializer (kernelOperations.Exp σ) t) := flatten i

/-- The action emitting an open statement, including the erased result of a command. -/
def statementAction {σ : Cde.Region} {t : Cde.Ty} (b : kernelOperations.Stm σ t) := b.run

theorem dim_param_run {σ : Cde.Region} (slot : Nat) (s : LLVM.BuildState) :
    (expressionAction (kernelOperations.dim (σ := σ) (.param slot))).run s =
      match s.dimensions[slot]? with
      | some v => .ok (v,s)
      | none => .error s!"Unbound procedure dimension {slot}" := by
  change (dimension (.param slot)).run s = _
  unfold dimension
  have current : (getThe LLVM.BuildState : Build LLVM.BuildState) s = .ok (s,s) := rfl
  cases h : s.dimensions[slot]? <;> simp only [StateT.run, StateT.bind, bind, Except.bind, get, current, h] <;> rfl

def procedureAction {ps : List CdeTop.Param} {r : Cde.Scalar} (p : kernelOperations.Proc ps r) :=
  p.run

def resultAction {σ : Cde.Region} {r : Cde.Scalar} (b : kernelOperations.Stm σ (.scalar r)) := result b.run

theorem statement_of_result {σ : Cde.Region} {r : Cde.Scalar} {b : kernelOperations.Stm σ (.scalar r)}
    {s t : LLVM.BuildState} {ret : VarId} (compiled : (resultAction b).run s = .ok (ret,t)) :
    (statementAction b).run s = .ok (.var ret,t) := by
  change ((statementAction b).run s >>= _) = _ at compiled
  cases h : (statementAction b).run s with
  | error msg => rw [h] at compiled; cases compiled
  | ok pair =>
    obtain ⟨arg, finish⟩ := pair
    rw [h] at compiled
    cases arg <;> cases compiled
    rfl

/-- Bind the caller's length and writable address directly as the two native parameters. -/
def compileMutArray {k r : Cde.Scalar} (name : String) (p : CdeTop.MutArrayKernel k r) :
    Except String LLVM.Function := do
  NativeABI.validateProcedure name false
  Build.function name (.scalar r) do
    let len ← Build.parameter .size
    let ptr ← Build.parameter .ptr
    modify fun s => { s with dimensions := s.dimensions.push len }
    let t := Cde.Ty.array (.param 0) (.scalar k)
    resultAction (p.body kernelOperations.toCde (n := .param 0) (σ := .local t .closed) (.here (register ptr)))

theorem lowerProcedure_kernel {ps : List CdeTop.Param} {r : Cde.Scalar} (p : CdeTop.Kernel ps r) :
    lowerProcedure (p top) = kernelBody p :=
  congrArg Procedure.run (CdeTop.Link.lower_kernel p target variables
    (fun _ defn proc => bindFunction defn.name proc) {})

theorem bound_open {scope : List CdeTop.Prototype} {ps : List CdeTop.Param} {r : Cde.Scalar}
    (p : CdeTop.OpenKernel scope ps r) (previous : CdeTop.Symbols top.Symbol scope)
    {entries : Array (CdeTop.Entry top.Symbol)} {name : String} {sym : top.Symbol ps r}
    (bound : top.bindProc entries name (p.build top previous) = .ok sym) :
    LLVM.Build.function name (.scalar r) (procedureAction (p.build kernelOperations (fun {_} i => (previous i).value))) =
      .ok (linkedFunction sym) := by
  have targetValue := CdeTop.Link.bind_value_of_ok (C := target)
    (interpret := fun _ defn p => bindFunction defn.name p)
    (scope := entries) (name := name) (proc := p.build top previous) (symbol := sym) bound
  change (do let f ← LLVM.Build.function name (.scalar r) (lowerProcedure (p.build top previous))
             pure (⟨f⟩ : Symbol ps r)) = .ok sym.value at targetValue
  obtain ⟨f,h,same⟩ := CdeTop.exists_of_bind_eq_ok targetValue
  have project := CdeTop.Link.lower_open (C := target) (vars := variables)
    (link := fun _ defn proc => bindFunction defn.name proc) p @previous {}
  have action := congrArg Procedure.run project
  change lowerProcedure (p.build top previous) = procedureAction (p.build kernelOperations (fun {_} i => (previous i).value)) at action
  rw [← action]
  exact h.trans (congrArg (fun x => Except.ok x.function) (Except.ok.inj same))

private theorem symbol_of_compileModule_define {ps : List CdeTop.Param} {r : Cde.Scalar}
    {name : String} {proc : Proc ps r} {program : LLVM.Program}
    (compiled : compileModule (top.define name proc) = .ok program) :
    ∃ sym, top.bindProc #[] name proc = .ok sym ∧ program = #[sym.value.function] := by
  unfold compileModule at compiled
  obtain ⟨⟨ref, entries⟩, linked, result⟩ := CdeTop.exists_of_bind_eq_ok compiled
  unfold CdeTop.Module.link at linked
  obtain ⟨⟨_, _⟩, built, checked⟩ := CdeTop.exists_of_bind_eq_ok linked
  rw [CdeTop.linkWith_define] at built
  obtain ⟨sym, bound, exports⟩ := CdeTop.exists_of_bind_eq_ok built
  cases exports
  obtain ⟨_, _, out⟩ := CdeTop.exists_of_bind_eq_ok checked
  cases out
  cases result
  exact ⟨sym, bound, by simp⟩

/-- Successful code generation checks the standalone name and lexical body. -/
theorem validate_of_compileKernel {ps : List CdeTop.Param} {r : Cde.Scalar} {name : String}
    {p : CdeTop.Kernel ps r} {program : LLVM.Program} (compiled : compileKernel name p = .ok program) :
    CdeTop.Link.validate (fun _ => false) name ps r (p top).describe = .ok () := by
  obtain ⟨sym, bound, _⟩ := symbol_of_compileModule_define compiled
  simpa only [CdeTop.Link.contains_empty] using CdeTop.Link.validate_of_bind (C := target)
    (interpret := fun _ defn proc => bindFunction defn.name proc)
    (scope := #[]) (symbol := sym) bound

/-- In a successfully linked singleton module, the sole declaration is exactly the function
constructed from the recorded procedure. Link validation can still reject the definition. -/
theorem function_of_compileModule_define {ps : List CdeTop.Param} {r : Cde.Scalar}
    {name : String} {proc : Proc ps r} {program : LLVM.Program}
    (compiled : compileModule (top.define name proc) = .ok program) :
    ∃ f, Build.function name (.scalar r) (lowerProcedure proc) = .ok f ∧ program = #[f] := by
  obtain ⟨sym, bound, rfl⟩ := symbol_of_compileModule_define compiled
  have targetValue := CdeTop.Link.bind_value_of_ok (C := target)
    (interpret := fun _ defn p => bindFunction defn.name p)
    (scope := #[]) (name := name) (proc := proc) (symbol := sym) bound
  change (do let f ← Build.function name (.scalar r) (lowerProcedure proc)
             pure (⟨f⟩ : Symbol ps r)) = .ok sym.value at targetValue
  obtain ⟨f, built, value⟩ := CdeTop.exists_of_bind_eq_ok targetValue
  have same : f = sym.value.function := congrArg Symbol.function (Except.ok.inj value)
  exact ⟨f, built, by simp [same]⟩

/-- The public compiler emits exactly the declaration generated by the kernel on the
native operations, including all argument binders. -/
theorem function_of_compileKernel {ps : List CdeTop.Param} {r : Cde.Scalar} {name : String}
    {p : CdeTop.Kernel ps r} {ir : LLVM.Program} (compiled : compileKernel name p = .ok ir) :
    ∃ f, Build.function name (.scalar r) (kernelBody p) = .ok f ∧ ir = #[f] := by
  obtain ⟨f, built, out⟩ := function_of_compileModule_define compiled
  exact ⟨f, by rwa [← lowerProcedure_kernel], out⟩

/-- Recover the final builder state and return register of the actual linked declaration. -/
theorem state_of_compileKernel {ps : List CdeTop.Param} {r : Cde.Scalar} {name : String}
    {p : CdeTop.Kernel ps r} {ir : LLVM.Program} (compiled : compileKernel name p = .ok ir) :
    ∃ v endState, (kernelBody p).run { owner := .mkSimple name } = .ok (v, endState) ∧
      ir = #[Build.finish (.mkSimple name) (.scalar r) v endState] := by
  obtain ⟨f, made, rfl⟩ := function_of_compileKernel compiled
  unfold Build.function at made
  obtain ⟨⟨v, s⟩, ran, same⟩ := CdeTop.exists_of_bind_eq_ok made
  cases same
  exact ⟨v, s, ran, rfl⟩

def ppModule {α : Type} (program : top.Module α) [CdeTop.CheckExport top α] : IO String := do
  (← IO.ofExcept (compileModule program)).toLLVM

def ppProc {ps : List CdeTop.Param} {r : Cde.Scalar} (name : String) (p : top.Proc ps r) :
    IO String := ppModule (top.define name p)

/-- The selected export and all linked definitions needed to execute it. -/
def moduleEntry {ps : List CdeTop.Param} {r : Cde.Scalar} (program : top.Module (CdeTop.Ref top ps r)) :
    Except String (String × LLVM.Program) := do
  let (f, entries) ← program.link
  return (f.name, entries.map (·.symbol.value.function))

open LLVM.Build (BodyAction)
attribute [local irreducible] LLVM.Build.BodyAction

private theorem dimension_body (n : Cde.Dim) : BodyAction (dimension n) := by
  cases n with
  | fixed _ => exact .literal _ _
  | param slot =>
    apply BodyAction.bind .get; intro s
    cases s.dimensions[slot]? with
    | none => exact .throw _
    | some v => exact .pure _

-- Only the branches selected by compile-time types and policies take part in building code.
local macro "body_steps" : tactic => `(tactic| (
  repeat' first
    | assumption
    | apply BodyAction.literal
    | exact BodyAction.primitive _ _
    | apply BodyAction.check
    | apply dimension_body
    | apply BodyAction.pure
    | apply BodyAction.choose
    | apply BodyAction.ifThenElse
    | apply BodyAction.loop
    | apply BodyAction.foldlM
    | apply BodyAction.forIn
    | apply BodyAction.bind
    | intro _
    | split))

theorem quotient_body (t : NativeType) (op : Binary) (a b z : VarId) : BodyAction (quotient t op a b z) := by
  unfold quotient
  body_steps

private theorem bounded_body (mul : Bool) (a b lim : VarId) (policy : Cde.SizeOverflow) : BodyAction (bounded mul a b lim policy) := by
  have finish (op : Binary) (ok : VarId) : BodyAction (match policy with
      | .clamp => Build.choose .size ok (bin .size op a b) (pure lim)
      | .reject => do Build.check ok; bin .size op a b) := by
    cases policy with
    | clamp => exact .choose _ _ (.primitive _ _) (.pure _)
    | reject => exact .bind (.check _) fun _ => .primitive _ _
  cases mul with
  | false =>
    exact .bind (.primitive _ _) fun _ => .bind (.primitive _ _) fun _ => .bind (.primitive _ _) fun _ =>
      .bind (.primitive _ _) fun ok => finish .add ok
  | true =>
    exact .bind (.literal _ _) fun z => .bind (.primitive _ _) fun _ => .bind (quotient_body .size .udiv lim b z) fun _ =>
      .bind (.primitive _ _) fun _ => .bind (.primitive _ _) fun ok => finish .mul ok

private theorem element_body (t : Cde.Ty) (a i : VarId) : BodyAction (element t a i) := by
  unfold element
  body_steps

private theorem read_body (t : Cde.Ty) (v : VarId) : BodyAction (read t v) := by
  unfold read
  split <;> body_steps

private theorem counted_body {σ t} (lo hi : VarId) (f : Value σ t → Statement σ .unit)
    (ok : ∀ i : VarId, BodyAction (f ⟨pure i⟩).run) : BodyAction (counted lo hi f) := by
  unfold counted countedRegisters
  apply BodyAction.bind _ fun _ => .pure _
  apply BodyAction.loop
  · intro i; exact .primitive _ _
  · intro i
    exact .bind (.bind (ok _) fun _ => .bind (.literal _ _) fun _ => .primitive _ _) fun _ => .pure _

private def bodyRelation (A : CdeTop.Operations) : CdeTop.Operations.Relation A kernelOperations where
  exp _ _ _ b := BodyAction b.run
  stm _ _ _ b := BodyAction b.run
  proc _ _ _ _ := True
  symbol _ _ _ _ := False

private theorem initializer_body {A : CdeTop.Operations} {σ : Cde.Region} {t : Cde.Ty} {a b}
    (init : (bodyRelation A).toRelation.Initializers σ (t := t) a b) : BodyAction (flatten b) := by
  induction init with
  | value h => exact .bind h fun _ => .pure _
  | array _ ih => exact .bind (.vector ih) fun _ => .pure _

local macro "frame_op" : tactic => `(tactic| (
  repeat' intro _
  first | assumption | (body_steps; done) |
    (repeat' first | assumption | apply quotient_body | apply bounded_body | apply read_body | apply element_body |
      (body_steps; done) | apply BodyAction.bind | apply BodyAction.choose | intro _ | split)))

private theorem body_laws (A : CdeTop.Operations) (unused : ∀ σ t, A.Exp σ t) : (bodyRelation A).Laws where
  num := by
    intro σ k
    constructor <;> try (frame_op; done)
    intro x
    cases k with
    | int i => exact .literal _ _
    | f32 | f64 => exact .bind (.literal _ _) fun _ => .primitive _ _
  sizeOps := by intro σ; constructor <;> frame_op
  convert := by frame_op
  modConst := by frame_op
  logAnd := by frame_op
  and := by frame_op
  or := by frame_op
  cond := by frame_op
  check := by frame_op
  dim := by frame_op
  fin := by frame_op
  checkFin := by frame_op
  arrayGet' := by frame_op
  arraySet := by frame_op
  borrow := by frame_op
  load := by frame_op
  store := by frame_op
  elementAddr := by frame_op
  unit := by frame_op
  seq := by frame_op
  if_ := by
    intro σ a b test x y yes l m no
    exact .bind test fun id => .bind (.ifThenElse id (.map _ yes) (.map _ no)) fun _ => .pure _
  letL := by
    intro σ t u hv a b h f g next
    exact .bind h fun v => next (a := a) (b := ⟨pure v⟩) (.pure _)
  for_ := by
    intro σ a b lo x y hi f g next
    exact .bind lo fun l => .bind hi fun u => counted_body l u g fun v => next (a := a) (b := ⟨pure v⟩) (.pure _)
  forFin := by
    intro σ n f g next
    apply BodyAction.bind (.literal _ _); intro z
    apply BodyAction.bind (dimension_body n); intro hi
    apply counted_body
    intro v
    exact next (a := A.checkFin n (A.dim n)) (b := ⟨pure v⟩) (.pure _)
  newRef := by
    intro σ t u hv lt lu
    dsimp only
    intro a b h f g next
    exact .bind h fun _ => .bind (.primitive _ _) fun ptr => .bind (.primitive _ _) fun _ =>
      next (a := unused _ _) (b := ⟨pure ptr⟩) (.pure _)
  newArray := by
    intro σ t u n pos base lt lu
    dsimp only
    intro a b h f g next
    apply BodyAction.bind (initializer_body h); intro values
    apply BodyAction.bind (.primitive _ _); intro ptr
    apply BodyAction.bind _ fun _ => next (a := unused _ _) (b := ⟨pure ptr⟩) (.pure _)
    apply BodyAction.forIn
    intro pair _
    obtain ⟨val, idx⟩ := pair
    body_steps
  weaken := by frame_op
  while_ := by frame_op
  ret := by frame_op
  procBody := by
    repeat' intro _
    exact True.intro
  argBase := by
    repeat' intro _
    exact True.intro
  argArray := by
    repeat' intro _
    exact True.intro
  call := by intro σ ps r a b no; exact False.elim no

/-- Compiling any supported open statement keeps the procedure parameters and dimension
registers intact. Bound operands are allowed any action satisfying that same structural property. -/
theorem state_of_statement {A : CdeTop.Operations} (unused : ∀ σ t, A.Exp σ t)
    {R : CdeTop.Operations.Relation A kernelOperations} {r : Cde.Scalar} {a b}
    (h : CdeTop.Operations.Derives R (.stm .closed (.scalar r)) a b)
    (operands : ∀ {σ t x y}, R.exp σ t x y → BodyAction (expressionAction y))
    (closed : ∀ {ps k x y}, R.symbol ps k x y → False) : BodyAction (resultAction b) := by
  have statement := h.interpret (body_laws A unused) ⟨operands, closed⟩
  apply BodyAction.bind statement
  intro arg
  cases arg with
  | var id => exact .pure _
  | erased => exact .throw _

end LeanGen.LLVMCde
