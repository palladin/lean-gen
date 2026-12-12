import LeanGen.Kraken.Leaf
import LeanGen.Kraken.Operations
import LeanGen.CdeTop.Projection

/-! A final interpretation that builds Kraken AArch64 programs directly. -/

set_option autoImplicit false

namespace LeanGen.KrakenCde
open AArch64 (Build Slot NativeType)
open AArch64.Build (bin cmp Binary)

structure Value (_ : Cde.Region) (_ : Cde.Ty) where
  run : Build Slot

structure Statement (_ : Cde.Region) (_ : Cde.Ty) where
  run : Build (Option Slot)

def dimension : Cde.Dim → Build Slot
  | .fixed n => Build.literal .size n
  | .param slot => do
    let some v := (← get).dimensions[slot]? | throw s!"Unbound procedure dimension {slot}"
    return v

def numeric {σ : Cde.Region} (k : Cde.Scalar) : Cde.Num (Value σ) k :=
  let t := NativeType.scalar k
  let signed := k.intType?.any (·.isSigned)
  let arith (i : Binary) (f : AArch64.Runtime.FloatOp) (x y : Value σ (.scalar k)) : Value σ (.scalar k) :=
    ⟨do
      let a ← x.run
      let b ← y.run
      if k.intType?.isSome then bin t i a b else Build.fp k f a b⟩
  let compare (u s : CondCode) (f : AArch64.Runtime.FloatOp)
      (x y : Value σ (.scalar k)) : Value σ .bool :=
    ⟨do
      let a ← x.run
      let b ← y.run
      if k.intType?.isSome then cmp t (if signed then s else u) a b else Build.fp k f a b⟩
  { lit := fun x => ⟨Build.literal t (k.toBits x)⟩
    add := arith .add .add
    sub := arith .sub .sub
    mul := arith .mul .mul
    neg := fun x => ⟨do
      let v ← x.run
      if k.intType?.isSome then bin t .sub (.literal 0) v
      else bin t .xor v (.literal (2 ^ (k.width - 1)))⟩
    div := arith (if signed then .sdiv else .udiv) .div
    equal := compare .EQ .EQ .eq
    lt := compare .CC .LT .lt
    gt := compare .HI .GT .gt }

def bounded (multiply : Bool) (a b limit : Slot) (policy : Cde.SizeOverflow) : Build Slot := do
  let ok ← if multiply then do
    let zero ← Build.literal .size 0
    let bZero ← cmp .size .EQ b zero
    let maxA ← bin .size .udiv limit b
    bin .flag .or bZero (← cmp .size .LS a maxA)
  else do
    let aFits ← cmp .size .LS a limit
    let remaining ← bin .size .sub limit a
    bin .flag .and aFits (← cmp .size .LS b remaining)
  let result := bin .size (if multiply then .mul else .add) a b
  match policy with
  | .clamp => Build.choose ok result (pure limit)
  | .reject => do Build.check ok; result

def sizes {σ : Cde.Region} : Cde.SizeOps (Value σ) where
  add x y lim p := ⟨do bounded false (← x.run) (← y.run) (← lim.run) p⟩
  mul x y lim p := ⟨do bounded true (← x.run) (← y.run) (← lim.run) p⟩
  distance x y := ⟨do
    let a ← x.run
    let b ← y.run
    Build.check (← cmp .size .LS a b)
    bin .size .sub b a⟩
  div x y := ⟨do bin .size .udiv (← x.run) (← y.run)⟩
  mod x y := ⟨do
    let a ← x.run
    bin .size .urem a (← y.run)⟩
  lt x y := ⟨do cmp .size .CC (← x.run) (← y.run)⟩
  equal x y := ⟨do cmp .size .EQ (← x.run) (← y.run)⟩
  ofByte x := ⟨x.run⟩
  toUInt64 x := ⟨x.run⟩

/-- A row is a pointer to its first leaf, including when its logical width is zero. -/
def element (t : Cde.Ty) (base index : Slot) : Build Slot := do
  let offset ← (AArch64.arrayDimensions t).foldlM (fun acc dim => do bin .size .mul acc (← dimension dim)) index
  Build.offset (AArch64.leafType t) base offset

def read (t : Cde.Ty) (p : Slot) : Build Slot := do
  if t matches .array .. then return p
  Build.read (AArch64.nativeType t) p

def flatten {σ : Cde.Region} {t : Cde.Ty} :
    Cde.Initializer (Value σ) t → Build (Array Slot)
  | @Cde.Initializer.value _ _ _ x => do return #[← x.run]
  | .array xs => do return (← Vector.ofFnM fun i => flatten (xs i)).toArray.flatten

def counted {σ : Cde.Region} {t : Cde.Ty} (lo hi : Slot)
    (body : Value σ t → Statement σ .unit) : Build (Option Slot) := do
  Build.counted lo hi fun i => discard (body ⟨pure i⟩).run
  return none

def initializeCells (ty : NativeType) (p : Slot) (values : Array Slot) : Build Unit := do
  for v in values, i in [0:values.size] do
    Build.store ty (← Build.offset ty p (.literal i)) v

def writeValue (t : Cde.Ty) (address value : Build Slot) : Build (Option Slot) := do
  let dest ← address
  Build.store (AArch64.nativeType t) dest (← value)
  return none

private abbrev emitter : Cde where
  Exp := Value
  Stm := Statement
  num k {_} := numeric k
  sizeOps {_} := sizes
  convert src dst x := ⟨do Build.convert src dst (← x.run)⟩
  modConst x n _ := ⟨do bin (.scalar .u32) .urem (← x.run) (← Build.literal (.scalar .u32) n.toNat)⟩
  logAnd x y := ⟨do bin (.scalar .u32) .and (← x.run) (← y.run)⟩
  and x y := ⟨do Build.choose (← x.run) y.run (Build.literal .flag 0)⟩
  or x y := ⟨do Build.choose (← x.run) (Build.literal .flag 1) y.run⟩
  cond {_ _} _ p x y := ⟨do Build.choose (← p.run) x.run y.run⟩
  check p x := ⟨do Build.check (← p.run); x.run⟩
  dim n := ⟨dimension n⟩
  fin i := ⟨dimension (.fixed i.val)⟩
  checkFin n i := ⟨do
    let v ← i.run
    Build.check (← cmp .size .CC v (← dimension n))
    return v⟩
  forFin n body := ⟨do counted (← Build.literal .size 0) (← dimension n) body⟩
  arrayGet' {_ _ t} a i := ⟨do read t (← element t (← a.run) (← i.run))⟩
  arraySet {_ _ t} _ xs i x := ⟨writeValue t (do element t (← xs.pointer.run) (← i.run)) x.run⟩
  borrow p := ⟨p.run⟩
  load {_ t _} _ p := ⟨do read t (← p.run)⟩
  store {_ t _} _ _ p x := ⟨writeValue t p.run x.run⟩
  elementAddr {_ t _ _} p i := ⟨do element t (← p.run) (← i.run)⟩
  unit := ⟨pure none⟩
  seq p q := ⟨do let _ ← p.run; q.run⟩
  if_ p x y := ⟨do
    Build.ifThenElse (← p.run) (discard x.run) (discard y.run)
    return none⟩
  letL x body := ⟨do let v ← x.run; (body ⟨pure v⟩).run⟩
  newRef {_ t _} _ _ _ init body := ⟨do
    let v ← init.run
    let p ← Build.alloc (AArch64.nativeType t) 1
    Build.store (AArch64.nativeType t) p v
    (body ⟨pure p⟩).run⟩
  newArray {_ t _ _} _ _ _ _ init body := ⟨do
    let values ← flatten init
    let p ← Build.alloc (AArch64.leafType t) values.size
    initializeCells (AArch64.leafType t) p values
    (body ⟨pure p⟩).run⟩
  weaken x := ⟨x.run⟩
  for_ lo hi body := ⟨do counted (← lo.run) (← hi.run) body⟩
  while_ p body := ⟨do
    Build.loop p.run (discard body.run)
    return none⟩
  ret x := ⟨do return some (← x.run)⟩

private def variables : CdeTop.Link.Variables emitter where
  input := ⟨throw "Unbound kernel variable"⟩
  address _ := ⟨throw "Unbound kernel address"⟩

abbrev backend := CdeTop.Link.backend emitter variables
abbrev Exp := backend.Exp
abbrev Stm := backend.Stm
abbrev ArrayArg (slot : Nat) (t : Cde.Ty) := Exp .closed (.array (.param slot) t)

private def external {σ : Cde.Region} {t : Cde.Ty} (key : String) (value : Build Slot) : Exp σ t :=
  CdeTop.Link.external key (⟨value⟩ : Value σ t)

private def formal (key : String) : Build Slot := do
  let some v := (← get).formals[key]? | throw s!"Unbound kernel argument {key}"
  return v

private def inputArg {σ : Cde.Region} {t : Cde.Ty} (slot : Nat) (key : String) :
    Exp σ (.array (.param slot) t) := external key (formal key)

def result (action : Build (Option Slot)) : Build Slot := do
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
  | _ => []

private def capacityCheck (capacity : Slot) (dims : List Slot) : Build Unit := do
  let zero ← Build.literal .size 0
  let mut available := capacity
  let mut empty ← Build.literal .flag 0
  for d in dims do
    empty ← bin .flag .or empty (← cmp .size .EQ d zero)
    available ← bin .size .udiv available d
  let positive ← cmp .size .CC zero available
  Build.check (← bin .flag .or empty positive)

private def rawFunction {σ : Cde.Region} {t : Cde.Ty} (name : String) (buffers : List Buffer)
    (indices : List String) (program : Stm σ t) (prepare : Build Unit := pure ()) :
    Except String AArch64.Function := do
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
  Build.function name (AArch64.nativeType t) do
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
      capacityCheck (← formal b.capacity) ((← formal b.size) :: (← (AArch64.arrayDimensions b.element).mapM dimension))
    prepare
    result (program.lower {}).run

/-- Bind one read-only array and lower its body at the declared scalar result type. -/
def compileArray (element result : Cde.Scalar) (name : String)
    (program : ArrayArg 0 (.scalar element) → Stm .closed (.scalar result)) : Except String AArch64.Function :=
  rawFunction name [⟨"input", "n", .scalar element, false⟩] [] (program (inputArg 0 "input"))

private def indexNames (count : Nat) := Vector.ofFn fun i : Fin count => s!"arg{i.val}"

private def indexArgs {σ : Cde.Region} {count : Nat} (names : Vector String count) : Vector (Exp σ .index) count :=
  names.map fun key => external key (formal key)

def compileIndexedArray (element result : Cde.Scalar) {count : Nat} (name : String)
    (program : ArrayArg 0 (.scalar element) → Vector (Exp .closed .index) count →
      Stm .closed (.scalar result)) : Except String AArch64.Function :=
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
    (kernel : MatrixKernel backend shape element result) : Except String AArch64.Function :=
  let keys := (match shape with | .fixed .. => [] | .dynamic => ["rows", "cols"]) ++ ["row", "col"]
  rawFunction name [⟨"input", "n", .scalar element, false⟩] keys
    (kernel (external "input" (formal "input")) (external "row" (formal "row"))
      (external "col" (formal "col"))) do
    let rows ← dimension shape.rows
    let cols ← dimension shape.cols
    capacityCheck (← formal "n") [rows, cols]
    Build.check (← cmp .size .CC (← formal "row") rows)
    Build.check (← cmp .size .CC (← formal "col") cols)

private def compileTwo {σ : Cde.Region} {α β γ : Cde.Ty} (name : String)
    (program : Exp σ (.array (.param 0) α) → Exp σ (.array (.param 1) β) → Stm σ γ)
    (indices : List String := []) : Except String AArch64.Function :=
  let needsFlat (slot : Nat) (t : Cde.Ty) := (AArch64.arrayDimensions t).any fun
    | .fixed n => n == 0
    | .param k => k > slot
  let flat := needsFlat 0 α || needsFlat 1 β
  let buffers := [⟨"left", "nl", α, flat && (α matches .array ..)⟩,
                  ⟨"right", "nr", β, flat && (β matches .array ..)⟩]
  rawFunction name buffers indices (program (inputArg 0 "left") (inputArg 1 "right"))

def compileArrays (left right result : Cde.Scalar) (name : String)
    (program : ArrayArg 0 (.scalar left) → ArrayArg 1 (.scalar right) → Stm .closed (.scalar result)) : Except String AArch64.Function :=
  compileTwo name program

/-- Two raw buffers and size arguments share the caller storage required by pointer elements. -/
abbrev IndexedArraysKernel (α β : Cde.Ty) (result : Cde.Scalar) (count : Nat)
    (σ : Cde.Region := α.inputScope β.inputScope) :=
  Exp σ (.array (.param 0) α) → Exp σ (.array (.param 1) β) →
    Vector (Exp σ .index) count → Stm σ (.scalar result)

def compileIndexedArrays {σ : Cde.Region} {α β : Cde.Ty} [Cde.IsBase α] [Cde.IsBase β] {result : Cde.Scalar}
    {count : Nat} (name : String) (program : IndexedArraysKernel α β result count σ) : Except String AArch64.Function :=
  let keys := indexNames count
  compileTwo name (fun a b => program a b (indexArgs keys)) keys.toList

def compilePair {α : Cde.Ty} [Cde.IsBase α] (name : String) (program : Cde.PairKernel α) : Except String AArch64.Function :=
  compileTwo name (program backend)

private structure Procedure (_ : List CdeTop.Param) (_ : Cde.Scalar) where
  run : Build Slot

private structure Symbol (_ : List CdeTop.Param) (_ : Cde.Scalar) where
  function : AArch64.Function

private def bindFunction {ps : List CdeTop.Param} {r : Cde.Scalar} (name : String)
    (body : Procedure ps r) : Except String (Symbol ps r) := do
  return ⟨← Build.function name (.scalar r) body.run⟩

/-- Accumulate the ABI operands in evaluation order. Each array contributes a length
and an address, and argument evaluation finishes before the named call. -/
def applyCall {σ : Cde.Region} {r : Cde.Scalar} (f : AArch64.Function) (params : List CdeTop.Param)
    (args : Build (Array Slot)) : CdeTop.Call (Value σ) r params :=
  match params with
  | [] => ⟨args >>= Build.call f.name f.signature⟩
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

private def interpret : CdeTop.Link.Bind target := fun _ defn p =>
  match AArch64.leaf? defn with
  | some f => pure ⟨f⟩
  | none => bindFunction defn.name p

abbrev top := CdeTop.Link.top target variables @interpret
abbrev Proc := top.Proc

private def compileEntries (entries : Array (CdeTop.Entry top.Symbol)) : Except String AArch64.Module :=
  AArch64.Module.verify id (entries.map (·.symbol.value.function))

/-- Link the generated procedure bodies in definition order and validate the
whole image, including collisions between labels in different procedures. -/
def compileModule {α : Type} (program : top.Module α) [CdeTop.CheckExport top α] :
    Except String AArch64.Module := do
  let (_, entries) ← program.link
  compileEntries entries

/-- Compile a uniform standalone kernel through the ordinary named-module linker. -/
def compileKernel {ps : List CdeTop.Param} {r : Cde.Scalar} (name : String)
    (kernel : CdeTop.Kernel ps r) : Except String AArch64.Module :=
  compileModule (kernel.define name top)

theorem compileModule_check {α : Type} {m : top.Module α} [CdeTop.CheckExport top α]
    {fs : AArch64.Module} (compiled : compileModule m = .ok fs) :
    fs.check = .ok () := by
  obtain ⟨_, _, out⟩ := CdeTop.exists_of_bind_eq_ok compiled
  exact (AArch64.Module.verify_ok.mp out).2

/-- Every successfully compiled module admits a Kraken layout, both alone
and with the runtime entries used for concrete execution. -/
theorem compileModule_layout {α : Type} {m : top.Module α} [CdeTop.CheckExport top α]
    {fs : AArch64.Module} (compiled : compileModule m = .ok fs) :
    AArch64.CodeLayout.Checked fs.program :=
  AArch64.Module.checked_layout (compileModule_check compiled)

theorem compileKernel_layout {ps : List CdeTop.Param} {r : Cde.Scalar} {name : String}
    {p : CdeTop.Kernel ps r} {fs : AArch64.Module} (compiled : compileKernel name p = .ok fs) :
    AArch64.CodeLayout.Checked fs.program :=
  compileModule_layout compiled

private theorem symbol_of_compileModule_define {ps : List CdeTop.Param} {r : Cde.Scalar}
    {name : String} {proc : Proc ps r} {program : AArch64.Module}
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
  have eq := (AArch64.Module.verify_ok.mp result).1
  exact ⟨sym, bound, by rw [← eq]; simp⟩

/-- Successful code generation checks the standalone name and lexical body. -/
theorem validate_of_compileKernel {ps : List CdeTop.Param} {r : Cde.Scalar} {name : String}
    {p : CdeTop.Kernel ps r} {program : AArch64.Module} (compiled : compileKernel name p = .ok program) :
    CdeTop.Link.validate (fun _ => false) name ps r (p top).describe = .ok () := by
  obtain ⟨sym, bound, _⟩ := symbol_of_compileModule_define compiled
  simpa only [CdeTop.Link.contains_empty] using CdeTop.Link.validate_of_bind (C := target)
    (interpret := @interpret)
    (scope := #[]) (symbol := sym) bound

/-- A validated source definition selected for single-register code always links.
The actual compiler returns exactly that function as its entire module. -/
theorem compileKernel_of_leaf {ps : List CdeTop.Param} {r : Cde.Scalar} {name : String}
    {p : CdeTop.Kernel ps r} {f : AArch64.Function}
    (valid : CdeTop.Link.validate (fun _ => false) name ps r (p top).describe = .ok ())
    (selected : AArch64.leaf? ⟨name, ps, r, (p top).describe {}⟩ = some f) :
    compileKernel name p = .ok #[f] := by
  have check : CdeTop.Link.validate (CdeTop.Link.contains (S := target.Symbol) #[])
      name ps r (p top).describe = .ok () := by
    rw [CdeTop.Link.contains_empty]
    exact valid
  have chosen : interpret #[] ⟨name, ps, r, (p top).describe {}⟩ ((p top).lower {}) =
      .ok (⟨f⟩ : Symbol ps r) := by
    unfold interpret
    rw [selected]
    rfl
  obtain ⟨sym, bound, value, named⟩ := CdeTop.Link.bind_of_validate (C := target)
    (interpret := @interpret) (scope := #[]) (proc := p top) check chosen
  have registered := CdeTop.Link.registered_singleton (B := target)
    (vars := variables) (link := @interpret) sym
  rw [named] at registered
  change top.bindProc #[] name (p top) = .ok sym at bound
  unfold compileKernel compileModule CdeTop.Kernel.define CdeTop.Module.link
  rw [CdeTop.linkWith_define, bound]
  simp only [bind, Except.bind, pure, Except.pure]
  dsimp only [CdeTop.CheckExport.check]
  rw [ite_eq_left registered]
  simp [pure, Except.pure, value, compileEntries]
  exact AArch64.Module.verify_ok.mpr ⟨rfl, AArch64.Leaf.check_of_selected selected⟩

/-- The operations beneath the named linker. A kernel's derivation can be
instantiated here without replaying the source or inspecting native output. -/
abbrev kernelOperations := target.toOperations

/-- The selected function behind a typed reference in a lowered procedure. -/
def callee {ps : List CdeTop.Param} {r : Cde.Scalar} (s : kernelOperations.Symbol ps r) :
    AArch64.Function := s.function

def operand {σ : Cde.Region} {t : Cde.Ty} (v : Slot) : kernelOperations.Exp σ t := ⟨pure v⟩

def expressionAction {σ : Cde.Region} {t : Cde.Ty} (v : kernelOperations.Exp σ t) : Build Slot := v.run

def statementAction {σ : Cde.Region} {t : Cde.Ty} (x : kernelOperations.Stm σ t) : Build (Option Slot) := x.run

def resultAction {σ : Cde.Region} {t : Cde.Ty} (x : kernelOperations.Stm σ t) : Build Slot := result x.run

def procedureAction {ps : List CdeTop.Param} {r : Cde.Scalar} (x : kernelOperations.Proc ps r) : Build Slot :=
  x.run

/-- Expose the exact ordered entries used by the module compiler. -/
theorem entries_of_compileModule {α : Type} (m : top.Module α) [CdeTop.CheckExport top α]
    {fs : AArch64.Module} (compiled : compileModule m = .ok fs) :
    ∃ value entries, m.linkWith @top.bindProc = .ok (value,entries) ∧
      fs = entries.map (fun e => callee e.symbol.value) := by
  obtain ⟨⟨value,entries⟩,linked,out⟩ := CdeTop.exists_of_bind_eq_ok compiled
  unfold CdeTop.Module.link at linked
  obtain ⟨⟨v,all⟩,built,result⟩ := CdeTop.exists_of_bind_eq_ok linked
  obtain ⟨_,_,eq⟩ := CdeTop.exists_of_bind_eq_ok result
  cases eq
  exact ⟨_, _, built, (AArch64.Module.verify_ok.mp out).1.symm⟩

/-- The selected function comes from the same validated open body, either
by the unary selector or by running the general instruction builder. -/
theorem bound_open {scope : List CdeTop.Prototype} {ps : List CdeTop.Param} {r : Cde.Scalar}
    (p : CdeTop.OpenKernel scope ps r) (previous : CdeTop.Symbols top.Symbol scope)
    {name : String} {sym : top.Symbol ps r}
    (bound : top.bindProc (CdeTop.Symbols.entries scope previous) name (p.build top previous) = .ok sym) :
    let describe := (p.build top previous).describe
    CdeTop.Link.validate (CdeTop.Link.contains (CdeTop.Symbols.entries scope previous))
      name ps r describe = .ok () ∧
    sym.definition = ⟨name,ps,r,describe {}⟩ ∧
    (callee sym.value).name = name ∧
    (AArch64.leaf? ⟨name,ps,r,describe {}⟩ = some (callee sym.value) ∨
      Build.function name (.scalar r)
        (procedureAction (p.build kernelOperations (fun {_} i => (previous i).value))) =
          .ok (callee sym.value)) := by
  let defs := CdeTop.Symbols.entries scope previous
  let proc := p.build top previous
  refine ⟨CdeTop.Link.validate_of_bind (C := target) (interpret := @interpret) bound,
    CdeTop.Link.definition_of_bind (C := target) (interpret := @interpret) bound, ?_⟩
  have impl := CdeTop.Link.bind_value_of_ok (C := target) (interpret := @interpret)
    (scope := defs) (name := name) (proc := proc) (symbol := sym) bound
  unfold interpret at impl
  cases h : AArch64.leaf? ⟨name,ps,r,proc.describe {}⟩ with
  | some f =>
    rw [h] at impl
    have eq : f = callee sym.value := congrArg Symbol.function (Except.ok.inj impl)
    refine ⟨?_, .inl (congrArg some eq)⟩
    rw [← eq]
    exact (AArch64.Leaf.selected_code h).2.2.1
  | none =>
    rw [h] at impl
    have project := CdeTop.Link.lower_open (C := target) (vars := variables)
      (link := @interpret) p @previous {}
    change bindFunction name (proc.lower {}) = .ok sym.value at impl
    unfold proc at impl
    rw [project] at impl
    obtain ⟨f,built,same⟩ := CdeTop.exists_of_bind_eq_ok impl
    have eq : f = callee sym.value := congrArg Symbol.function (Except.ok.inj same)
    refine ⟨?_,.inr (built.trans (congrArg Except.ok eq))⟩
    unfold Build.function at built
    obtain ⟨⟨_,_⟩,_,result⟩ := CdeTop.exists_of_bind_eq_ok built
    rw [← eq, ← (AArch64.CodeLayout.verify_ok.mp result).1]
    rfl

/-- When the single-register selector declines a body, the linker returns
exactly the program built by interpreting its final operations. -/
theorem function_of_compileKernel {ps : List CdeTop.Param} {r : Cde.Scalar} {name : String}
    {p : CdeTop.Kernel ps r} {program : AArch64.Module}
    (compiled : compileKernel name p = .ok program)
    (regular : AArch64.leaf? ⟨name, ps, r, (p top).describe {}⟩ = none) :
    ∃ f, Build.function name (.scalar r) (procedureAction (p.build kernelOperations)) = .ok f ∧
      program = #[f] := by
  obtain ⟨sym, bound, rfl⟩ := symbol_of_compileModule_define compiled
  have h := CdeTop.Link.bind_value_of_ok (C := target) (interpret := @interpret)
    (scope := #[]) (name := name) (proc := p top) (symbol := sym) bound
  unfold interpret at h
  rw [regular, CdeTop.Link.lower_kernel p target variables @interpret {}] at h
  change bindFunction name (p target) = .ok sym.value at h
  unfold bindFunction at h
  obtain ⟨f, built, eq⟩ := CdeTop.exists_of_bind_eq_ok h
  have value : f = sym.value.function := congrArg Symbol.function (Except.ok.inj eq)
  exact ⟨f, built, by rw [value]⟩

/-- Bind the caller's length and writable address directly as the two native parameters. -/
def compileMutArray {k r : Cde.Scalar} (name : String) (p : CdeTop.MutArrayKernel k r) :
    Except String AArch64.Function := do
  NativeABI.validateProcedure name false
  let f ← Build.function name (.scalar r) do
    let len ← Build.parameter .size
    let ptr ← Build.parameter .ptr
    modify fun s => { s with dimensions := s.dimensions.push len }
    let t := Cde.Ty.array (.param 0) (.scalar k)
    result (p.body emitter (n := .param 0) (σ := .local t .closed) (.here ⟨pure ptr⟩)).run
  AArch64.Module.verify (fun g => #[g]) f

theorem compileMutArray_check {k r : Cde.Scalar} {name : String}
    {p : CdeTop.MutArrayKernel k r} {f : AArch64.Function}
    (compiled : compileMutArray name p = .ok f) : AArch64.Module.check #[f] = .ok () := by
  obtain ⟨_, _, emit⟩ := CdeTop.exists_of_bind_eq_ok compiled
  obtain ⟨_, _, out⟩ := CdeTop.exists_of_bind_eq_ok emit
  exact (AArch64.Module.verify_ok.mp out).2

theorem compileMutArray_layout {k r : Cde.Scalar} {name : String}
    {p : CdeTop.MutArrayKernel k r} {f : AArch64.Function}
    (compiled : compileMutArray name p = .ok f) : AArch64.CodeLayout.Checked f.code := by
  simpa [AArch64.Module.program] using AArch64.Module.checked_layout (compileMutArray_check compiled)

def ppModule {α : Type} (program : top.Module α) [CdeTop.CheckExport top α] : IO String := do
  IO.ofExcept (← IO.ofExcept (compileModule program)).render

def ppProc {ps : List CdeTop.Param} {r : Cde.Scalar} (name : String) (p : top.Proc ps r) :
    IO String := ppModule (top.define name p)

/-- The selected export and all linked definitions needed to execute it. -/
def moduleEntry {ps : List CdeTop.Param} {r : Cde.Scalar} (program : top.Module (CdeTop.Ref top ps r)) :
    Except String (String × AArch64.Module) := do
  let (f, entries) ← program.link
  return (f.name, ← compileEntries entries)

end LeanGen.KrakenCde
