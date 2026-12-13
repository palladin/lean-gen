import LeanGen.Kraken.Native
import LeanGen.Kraken.Runtime
import LeanGen.CdeTop.Projection

/-! The two native interpretations share the binding and storage rules of Cde.
Each supplies its own instruction builders, calling convention and linker checks. -/

set_option autoImplicit false

namespace LeanGen.Native

/-- All operations that select machine instructions. The target owns its code
type, including the representation of complete functions and call sites. -/
structure Generator where
  D : Type
  literal : NativeType → Nat → Build D Slot
  parameter : NativeType → Build D Slot
  alloc : NativeType → Nat → Build D Slot
  convert : Cde.Scalar → Cde.Scalar → Slot → Build D Slot
  fp : Cde.Scalar → Runtime.FloatOp → Slot → Slot → Build D Slot
  bin : NativeType → Binary → Slot → Slot → Build D Slot
  cmp : NativeType → Comparison → Slot → Slot → Build D Slot
  offset : NativeType → Slot → Slot → Build D Slot
  read : NativeType → Slot → Build D Slot
  store : NativeType → Slot → Slot → Build D Unit
  check : Slot → Build D Unit
  choose : Slot → Build D Slot → Build D Slot → Build D Slot
  ifThenElse : Slot → Build D Unit → Build D Unit → Build D Unit
  counted : Slot → Slot → (Slot → Build D Unit) → Build D Unit
  loop : Build D Slot → Build D Unit → Build D Unit
  call : String → Signature → Array Slot → Build D Slot
  function : String → NativeType → Build D Slot → Except String (Function D)
  leaf? : CdeTop.Link.Definition → Option (Function D)
  verify : {α : Type} → (α → Module D) → α → Except String α

namespace Generator

structure Value (g : Generator) (_ : Cde.Region) (_ : Cde.Ty) where
  run : Build g.D Slot

structure Statement (g : Generator) (_ : Cde.Region) (_ : Cde.Ty) where
  run : Build g.D (Option Slot)

def dimension (g : Generator) : Cde.Dim → Build g.D Slot
  | .fixed n => g.literal .size n
  | .param slot => do
    let some v := (← get).dimensions[slot]? | throw s!"Unbound procedure dimension {slot}"
    return v

def numeric (g : Generator) {σ : Cde.Region} (k : Cde.Scalar) : Cde.Num (g.Value σ) k :=
  let t := NativeType.scalar k
  let signed := k.intType?.any (·.isSigned)
  let arith (i : Binary) (f : Runtime.FloatOp) (x y : g.Value σ (.scalar k)) : g.Value σ (.scalar k) :=
    ⟨do
      let a ← x.run
      let b ← y.run
      if k.intType?.isSome then g.bin t i a b else g.fp k f a b⟩
  let compare (u s : Comparison) (f : Runtime.FloatOp)
      (x y : g.Value σ (.scalar k)) : g.Value σ .bool :=
    ⟨do
      let a ← x.run
      let b ← y.run
      if k.intType?.isSome then g.cmp t (if signed then s else u) a b else g.fp k f a b⟩
  { lit := fun x => ⟨g.literal t (k.toBits x)⟩
    add := arith .add .add
    sub := arith .sub .sub
    mul := arith .mul .mul
    neg := fun x => ⟨do
      let v ← x.run
      if k.intType?.isSome then g.bin t .sub (.literal 0) v
      else g.bin t .xor v (.literal (2 ^ (k.width - 1)))⟩
    div := arith (if signed then .sdiv else .udiv) .div
    equal := compare .eq .eq .eq
    lt := compare .below .lt .lt
    gt := compare .above .gt .gt }

def bounded (g : Generator) (multiply : Bool) (a b limit : Slot) (policy : Cde.SizeOverflow) : Build g.D Slot := do
  let ok ← if multiply then do
    let zero ← g.literal .size 0
    let bZero ← g.cmp .size .eq b zero
    let maxA ← g.bin .size .udiv limit b
    g.bin .flag .or bZero (← g.cmp .size .atMost a maxA)
  else do
    let aFits ← g.cmp .size .atMost a limit
    let remaining ← g.bin .size .sub limit a
    g.bin .flag .and aFits (← g.cmp .size .atMost b remaining)
  let result := g.bin .size (if multiply then .mul else .add) a b
  match policy with
  | .clamp => g.choose ok result (pure limit)
  | .reject => do g.check ok; result

def sizes (g : Generator) {σ : Cde.Region} : Cde.SizeOps (g.Value σ) where
  add x y lim p := ⟨do g.bounded false (← x.run) (← y.run) (← lim.run) p⟩
  mul x y lim p := ⟨do g.bounded true (← x.run) (← y.run) (← lim.run) p⟩
  distance x y := ⟨do
    let a ← x.run
    let b ← y.run
    g.check (← g.cmp .size .atMost a b)
    g.bin .size .sub b a⟩
  div x y := ⟨do g.bin .size .udiv (← x.run) (← y.run)⟩
  mod x y := ⟨do
    let a ← x.run
    g.bin .size .urem a (← y.run)⟩
  lt x y := ⟨do g.cmp .size .below (← x.run) (← y.run)⟩
  equal x y := ⟨do g.cmp .size .eq (← x.run) (← y.run)⟩
  ofByte x := ⟨x.run⟩
  toUInt64 x := ⟨x.run⟩

/-- A row is a pointer to its first leaf, including when its logical width is zero. -/
def element (g : Generator) (t : Cde.Ty) (base index : Slot) : Build g.D Slot := do
  let offset ← (arrayDimensions t).foldlM (fun acc dim => do g.bin .size .mul acc (← g.dimension dim)) index
  g.offset (leafType t) base offset

def readAt (g : Generator) (t : Cde.Ty) (p : Slot) : Build g.D Slot := do
  if t matches .array .. | .member .. | .recordEnd then return p
  g.read (nativeType t) p

def flatten (g : Generator) {σ : Cde.Region} {t : Cde.Ty} :
    Cde.Initializer (g.Value σ) t → Build g.D (Array Slot)
  | @Cde.Initializer.value _ _ _ x => do return #[← x.run]
  | @Cde.Initializer.last _ _ _ _ x => flatten g x
  | @Cde.Initializer.cons _ _ _ _ _ _ _ x xs => do return (← flatten g x) ++ (← flatten g xs)
  | .array xs => do return (← Vector.ofFnM fun i => flatten g (xs i)).toArray.flatten

def countRange (g : Generator) {σ : Cde.Region} {t : Cde.Ty} (lo hi : Slot)
    (body : g.Value σ t → g.Statement σ .unit) : Build g.D (Option Slot) := do
  g.counted lo hi fun i => discard (body ⟨pure i⟩).run
  return none

def initializeCells (g : Generator) (ty : NativeType) (p : Slot) (values : Array Slot) : Build g.D Unit := do
  for v in values, i in [0:values.size] do
    g.store ty (← g.offset ty p (.literal i)) v

def writeValue (g : Generator) (t : Cde.Ty) (address value : Build g.D Slot) : Build g.D (Option Slot) := do
  let dest ← address
  g.store (nativeType t) dest (← value)
  return none

abbrev emitter (g : Generator) : Cde where
  Exp := g.Value
  Stm := g.Statement
  num k {_} := g.numeric k
  sizeOps {_} := g.sizes
  convert src dst x := ⟨do g.convert src dst (← x.run)⟩
  mod {_ k} x y := ⟨do
    g.bin (.scalar (.int k)) (if k.isSigned then .srem else .urem) (← x.run) (← y.run)⟩
  math {_ k} _ op x y := ⟨do g.fp k (.math op) (← x.run) (← y.run)⟩
  bitwise {_ k} op x y := ⟨do g.bin (.scalar (.int k)) (.ofBitOp op) (← x.run) (← y.run)⟩
  and x y := ⟨do g.choose (← x.run) y.run (g.literal .flag 0)⟩
  or x y := ⟨do g.choose (← x.run) (g.literal .flag 1) y.run⟩
  cond {_ _} _ p x y := ⟨do g.choose (← p.run) x.run y.run⟩
  check p x := ⟨do g.check (← p.run); x.run⟩
  dim n := ⟨g.dimension n⟩
  fin i := ⟨g.dimension (.fixed i.val)⟩
  checkFin n i := ⟨do
    let v ← i.run
    g.check (← g.cmp .size .below v (← g.dimension n))
    return v⟩
  forFin n body := ⟨do g.countRange (← g.literal .size 0) (← g.dimension n) body⟩
  arrayGet' {_ _ t} a i := ⟨do g.readAt t (← g.element t (← a.run) (← i.run))⟩
  borrow p := ⟨p.run⟩
  load {_ t _} _ p := ⟨do g.readAt t (← p.run)⟩
  store {_ t _} _ _ p x := ⟨g.writeValue t p.run x.run⟩
  fieldAddr p f := ⟨do g.offset .ptr (← p.run) (.literal f.wordOffset.toUInt64.toNat)⟩
  elementAddr {_ t _ _} p i := ⟨do g.element t (← p.run) (← i.run)⟩
  unit := ⟨pure none⟩
  seq p q := ⟨do let _ ← p.run; q.run⟩
  if_ p x y := ⟨do
    g.ifThenElse (← p.run) (discard x.run) (discard y.run)
    return none⟩
  letL x body := ⟨do let v ← x.run; (body ⟨pure v⟩).run⟩
  newRef {_ t _} _ _ _ init body := ⟨do
    let v ← init.run
    let p ← g.alloc (nativeType t) 1
    g.store (nativeType t) p v
    (body ⟨pure p⟩).run⟩
  newStorage {_ t _} _ _ _ init body := ⟨do
    let values ← g.flatten init
    let p ← g.alloc (leafType t) values.size
    g.initializeCells (leafType t) p values
    (body ⟨pure p⟩).run⟩
  weaken x := ⟨x.run⟩
  for_ lo hi body := ⟨do g.countRange (← lo.run) (← hi.run) body⟩
  while_ p body := ⟨do
    g.loop p.run (discard body.run)
    return none⟩
  ret x := ⟨do return some (← x.run)⟩

def variables (g : Generator) : CdeTop.Link.Variables g.emitter where
  input := ⟨throw "Unbound kernel variable"⟩
  address _ := ⟨throw "Unbound kernel address"⟩

abbrev backend (g : Generator) := CdeTop.Link.backend g.emitter g.variables
abbrev Exp (g : Generator) := g.backend.Exp
abbrev Stm (g : Generator) := g.backend.Stm
abbrev ArrayArg (g : Generator) (slot : Nat) (t : Cde.Ty) := g.Exp .empty (.array (.param slot) t)

private def external (g : Generator) {t : Cde.Ty} (key : String) (value : Build g.D Slot) : g.Exp .empty t :=
  CdeTop.Link.external key (⟨value⟩ : g.Value .empty t)

private def formal (g : Generator) (key : String) : Build g.D Slot := do
  let some v := (← get).formals[key]? | throw s!"Unbound kernel argument {key}"
  return v

private def inputArg (g : Generator) {t : Cde.Ty} (slot : Nat) (key : String) :
    g.ArrayArg slot t := g.external key (g.formal key)

def result (g : Generator) (action : Build g.D (Option Slot)) : Build g.D Slot := do
  let some v ← action | throw "Missing scalar result"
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
  | .member _ t u => bufferDimensions flat t ++ bufferDimensions flat u
  | _ => []

private def capacityCheck (g : Generator) (capacity : Slot) (dims : List Slot) : Build g.D Unit := do
  let zero ← g.literal .size 0
  let mut available := capacity
  let mut empty ← g.literal .flag 0
  for d in dims do
    empty ← g.bin .flag .or empty (← g.cmp .size .eq d zero)
    available ← g.bin .size .udiv available d
  let positive ← g.cmp .size .below zero available
  g.check (← g.bin .flag .or empty positive)

private def rawFunction (g : Generator) {t : Cde.Ty} (name : String) (buffers : List Buffer)
    (indices : List String) (program : g.Stm .empty t) (prepare : Build g.D Unit := pure ()) :
    Except String (Function g.D) := do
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
  g.function name (nativeType t) do
    for (key, ty) in params do
      let v ← g.parameter ty
      modify fun s => { s with formals := s.formals.insert key v }
    let dims ← (buffers.map (·.size) ++ indices).mapM g.formal
    modify fun s => { s with dimensions := dims.toArray }
    for b in buffers do
      for d in bufferDimensions false b.element do
        if let .param i := d then
          unless i < dims.length do throw s!"Unbound procedure dimension {i}"
    for b in flat do
      g.capacityCheck (← g.formal b.capacity) ((← g.formal b.size) :: (← (arrayDimensions b.element).mapM g.dimension))
    prepare
    g.result (program.lower {}).run

/-- Bind one read-only array and lower its body at the declared scalar result type. -/
def compileArray (g : Generator) (element result : Cde.Scalar) (name : String)
    (program : g.ArrayArg 0 (.scalar element) → g.Stm .empty (.scalar result)) : Except String (Function g.D) :=
  g.rawFunction name [⟨"input", "n", .scalar element, false⟩] [] (program (g.inputArg 0 "input"))

private def indexNames (count : Nat) := Vector.ofFn fun i : Fin count => s!"arg{i.val}"

private def indexArgs (g : Generator) {count : Nat} (names : Vector String count) :
    Vector (g.Exp .empty .index) count :=
  names.map fun key => g.external key (g.formal key)

def compileIndexedArray (g : Generator) (element result : Cde.Scalar) {count : Nat} (name : String)
    (program : g.ArrayArg 0 (.scalar element) → Vector (g.Exp .empty .index) count →
      g.Stm .empty (.scalar result)) : Except String (Function g.D) :=
  let keys := indexNames count
  g.rawFunction name [⟨"input", "n", .scalar element, false⟩] keys.toList
    (program (g.inputArg 0 "input") (g.indexArgs keys))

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
  C.Exp .empty (.array shape.rows (.array shape.cols (.scalar element))) →
    C.Exp .empty (.fin shape.rows) → C.Exp .empty (.fin shape.cols) → C.Stm .empty (.scalar result)

/-- Establish flat-buffer capacity and both coordinate bounds on entry. -/
def compileMatrix (g : Generator) (element result : Cde.Scalar) (shape : MatrixShape) (name : String)
    (kernel : MatrixKernel g.backend shape element result) : Except String (Function g.D) :=
  let keys := (match shape with | .fixed .. => [] | .dynamic => ["rows", "cols"]) ++ ["row", "col"]
  g.rawFunction name [⟨"input", "n", .scalar element, false⟩] keys
    (kernel (g.external "input" (g.formal "input")) (g.external "row" (g.formal "row"))
      (g.external "col" (g.formal "col"))) do
    let rows ← g.dimension shape.rows
    let cols ← g.dimension shape.cols
    g.capacityCheck (← g.formal "n") [rows, cols]
    g.check (← g.cmp .size .below (← g.formal "row") rows)
    g.check (← g.cmp .size .below (← g.formal "col") cols)

private def compileTwo (g : Generator) {α β γ : Cde.Ty} (name : String)
    (program : g.ArrayArg 0 α → g.ArrayArg 1 β → g.Stm .empty γ)
    (indices : List String := []) : Except String (Function g.D) :=
  let needsFlat (slot : Nat) (t : Cde.Ty) := (arrayDimensions t).any fun
    | .fixed n => n == 0
    | .param k => k > slot
  let flat := needsFlat 0 α || needsFlat 1 β
  let buffers := [⟨"left", "nl", α, flat && (α matches .array ..)⟩,
                  ⟨"right", "nr", β, flat && (β matches .array ..)⟩]
  g.rawFunction name buffers indices (program (g.inputArg 0 "left") (g.inputArg 1 "right"))

def compileArrays (g : Generator) (left right result : Cde.Scalar) (name : String)
    (program : g.ArrayArg 0 (.scalar left) → g.ArrayArg 1 (.scalar right) → g.Stm .empty (.scalar result)) : Except String (Function g.D) :=
  g.compileTwo name program

/-- Two raw buffers and size arguments share the caller storage required by pointer elements. -/
abbrev IndexedArraysKernel (g : Generator) (α β : Cde.Ty) (result : Cde.Scalar) (count : Nat) :=
  g.ArrayArg 0 α → g.ArrayArg 1 β →
    Vector (g.Exp .empty .index) count → g.Stm .empty (.scalar result)

def compileIndexedArrays (g : Generator) {α β : Cde.Ty} [Cde.IsBase α] [Cde.IsBase β] {result : Cde.Scalar}
    {count : Nat} (name : String) (program : g.IndexedArraysKernel α β result count) : Except String (Function g.D) :=
  let keys := indexNames count
  g.compileTwo name (fun a b => program a b (g.indexArgs keys)) keys.toList

def compilePair (g : Generator) {α : Cde.Ty} [Cde.IsBase α] (name : String) (program : Cde.PairKernel α) : Except String (Function g.D) :=
  g.compileTwo name (program g.backend)

structure Procedure (g : Generator) (_ : List CdeTop.Param) (_ : Cde.Scalar)
    (_ : Option Cde.Scalar := none) where
  run : Build g.D Slot

structure Symbol (g : Generator) (_ : List CdeTop.Param) (_ : Cde.Scalar) where
  function : (Function g.D)

def bindFunction (g : Generator) {ps : List CdeTop.Param} {r : Cde.Scalar} (name : String)
    (body : g.Procedure ps r) : Except String (g.Symbol ps r) := do
  return ⟨← g.function name (.scalar r) body.run⟩

/-- Accumulate the ABI operands in evaluation order. Each array contributes a length
and an address, and argument evaluation finishes before the named call. -/
def applyCall (g : Generator) {σ : Cde.Region} {r : Cde.Scalar} (f : Function g.D) (params : List CdeTop.Param)
    (args : Build g.D (Array Slot)) : CdeTop.Call (g.Value σ) r params :=
  match params with
  | [] => ⟨args >>= g.call f.name f.signature⟩
  | .base _ :: ps => fun x => applyCall g f ps (do return (← args).push (← x.run))
  | .array _ :: ps => fun {n} x => applyCall g f ps (do return ((← args).push (← g.dimension n)).push (← x.run))

/-- Both access modes bind one dimension and one address, in that order. -/
private def arrayParam (g : Generator) (next : Cde.Dim → Slot → Build g.D Slot) : Build g.D Slot := do
  let length ← g.parameter .size
  let ptr ← g.parameter .ptr
  let slot := (← get).dimensions.size
  modify fun s => { s with dimensions := s.dimensions.push length }
  next (.param slot) ptr

abbrev target (g : Generator) : CdeTop where
  toCde := g.emitter
  Proc ps r w := g.Procedure ps r w
  Symbol := g.Symbol
  procBody stmt := ⟨g.result stmt.run⟩
  argBase {k _ _ _} _ next := ⟨do
    let v ← g.parameter (.scalar k)
    (next ⟨pure v⟩).run⟩
  argArray mode _ := match mode with
    | .read => fun {_ _} next => ⟨g.arrayParam fun n ptr => (next (n := n) ⟨pure ptr⟩).run⟩
    | .write => fun body => ⟨g.arrayParam fun n ptr =>
        g.result (body (n := n) (.here ⟨pure ptr⟩)).run⟩
  bindProc _ name p := g.bindFunction name p
  call {ps _ _} f := g.applyCall f.function ps (pure #[])

def interpret (g : Generator) : CdeTop.Link.Bind g.target := fun _ defn p =>
  match g.leaf? defn with
  | some f => pure ⟨f⟩
  | none => g.bindFunction defn.name p

abbrev top (g : Generator) := CdeTop.Link.top g.target g.variables (@interpret g)
abbrev Proc (g : Generator) (ps : List CdeTop.Param) (r : Cde.Scalar)
    (writable : Option Cde.Scalar := none) := g.top.Proc ps r writable

def compileEntries (g : Generator) (entries : Array (CdeTop.Entry g.top.Symbol)) : Except String (Module g.D) :=
  g.verify id (entries.map (·.symbol.value.function))

/-- Link the generated procedure bodies in definition order and validate the
whole image, including collisions between labels in different procedures. -/
def compileModule (g : Generator) {α : Type} (program : g.top.Module α) [CdeTop.CheckExport g.top α] :
    Except String (Module g.D) := do
  let (_, entries) ← program.link
  g.compileEntries entries

/-- Compile a uniform standalone kernel through the ordinary named-module linker. -/
def compileKernel (g : Generator) {ps : List CdeTop.Param} {r : Cde.Scalar} (name : String)
    (kernel : CdeTop.Kernel ps r) : Except String (Module g.D) :=
  g.compileModule (kernel.define name g.top)

/-- Validate a standalone entry before lowering its recorded argument binders. -/
def compileProc (g : Generator) {ps : List CdeTop.Param} {r : Cde.Scalar} {w : Option Cde.Scalar}
    (name : String) (p : g.top.Proc ps r w) : Except String (Function g.D) := do
  let params := match w with | none => ps | some k => ps ++ [.array k]
  CdeTop.Link.validate (fun _ => false) name params r p.describe
  let f ← g.function name (.scalar r) (p.lower {}).run
  g.verify (fun fn => #[fn]) f

/-- The single-buffer specialization used by the in-place preservation theorem. -/
def compileMutArray (g : Generator) {k r : Cde.Scalar} (name : String) (p : CdeTop.MutArrayKernel k r) :
    Except String (Function g.D) :=
  g.compileProc name (p.proc g.top)

theorem lower_mutArray (g : Generator) {k r : Cde.Scalar} (p : CdeTop.MutArrayKernel k r) :
    (p.proc g.top).lower {} = p.proc g.target := by
  let scope : CdeTop.Link.Scope := { level := 1, arrays := 1 }
  change Procedure.mk (g.arrayParam fun n ptr => g.result
    ((p.body g.top (n := n) (σ := .local (.array n (.scalar k)) .empty)
      (.here (CdeTop.Link.bound 0 (⟨pure ptr⟩ : g.Value _ _)))).lower scope).run) = _
  simp only [CdeTop.Link.lower_mutArrayBody p g.target g.variables (@interpret g)]
  rfl

/-- The selected export and all linked definitions needed to execute it. -/
def moduleEntry (g : Generator) {ps : List CdeTop.Param} {r : Cde.Scalar} (program : g.top.Module (CdeTop.Ref g.top ps r)) :
    Except String (String × Module g.D) := do
  let (f, entries) ← program.link
  return (f.name, ← g.compileEntries entries)

end Generator
end LeanGen.Native
