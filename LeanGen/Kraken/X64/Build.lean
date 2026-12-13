import Std.Data.TreeSet
import LeanGen.Kraken.Compiler
import LeanGen.Kraken.X64.Plan

/-! System V AMD64 instruction selection. Each operation emits x86-64 steps.
The isolated Kraken environment expands these into typed x86-64 directives. -/

set_option autoImplicit false

namespace LeanGen.X64
open Native (Slot Signature NativeType Binary)

abbrev Function := Native.Function Step
abbrev Module := Array Function
abbrev Build := Native.Build Step

def Module.plan (fs : Module) : Plan := (Native.Module.directives fs).toArray

/-- Check the complete symbol table before passing code to Kraken. -/
def Module.checkWithImports (fs imports : Module) : Except String Unit := do
  Native.Module.checkSignatures (imports ++ fs)
  let mut labels : Std.TreeSet String := {}
  for f in fs do
    unless f.signature.args.size ≤ 8 do throw s!"Too many arguments in '{f.name}'"
    unless f.code.head?.any (fun d => match d with | .label s => s == f.name | _ => false) do
      throw s!"Missing entry point '{f.name}'"
    for d in f.code do
      if let .label s := d then
        if labels.contains s then throw s!"Duplicate x86-64 label '{s}'"
        labels := labels.insert s
  for f in fs do
    for d in f.code do
      match d with
      | .jump s | .branchZero _ _ s | .branchAtLeast s =>
        unless labels.contains s do throw s!"Missing x86-64 label '{s}'"
      | .call name n =>
        let valid := match name with
          | "abort" => n == 0
          | "lean_gen_f32" | "lean_gen_f64" | "lean_gen_cast" => n == 3
          | _ => f.callees.any fun (s, sig) => s == name && sig.args.size == n
        unless valid do throw s!"Unknown callee or incorrect arity for '{name}'"
      | _ => pure ()

def Module.check (fs : Module) : Except String Unit := fs.checkWithImports #[]

def Module.verify {α : Type} (project : α → Module) (x : α) : Except String α :=
  (project x).check.map fun _ => x

theorem Module.verify_ok {α : Type} {project : α → Module} {x y : α} :
    Module.verify project x = .ok y ↔ x = y ∧ (project y).check = .ok () :=
  Native.verify_result (check := fun x => (project x).check)

def argument (i : Nat) : Except String Word := do
  let some r := (#[.arg0, .arg1, .arg2, .arg3, .arg4, .arg5, .arg6, .arg7] : Array Word)[i]?
    | throw "x86-64 kernels support up to eight argument words"
  return r

namespace Build

def emit (d : Step) : Build Unit := modify fun s => { s with code := s.code.push d }

def fresh : Build String := do
  let s ← get
  set { s with nextLabel := s.nextLabel + 1 }
  return s!".L_{s.name}_{s.nextLabel}"

def literal (ty : NativeType) (n : Nat) : Build Slot := do
  unless n < 2 ^ (ty.bytes * 8) do throw s!"Literal {n} exceeds its native width"
  return .literal n

def reserve (bytes : Nat) : Build Nat := do
  let off := (← get).size
  let size := off + ((max 1 bytes + 7) / 8) * 8
  if size > 32768 then throw "Kernel stack frame exceeds 32 KiB"
  modify fun s => { s with size }
  return off

def alloc (ty : NativeType) (count : Nat) : Build Slot := do
  return .address (← reserve (ty.bytes * count))

def load (r : Word) : Slot → Build Unit
  | .literal n => emit (.literal r n)
  | .stack off => emit (.load .double r .stack off)
  | .address off => emit (.offset r .stack off)

def save (r : Word) : Build Slot := do
  let off ← reserve 8
  emit (.store .double r .stack off)
  return .stack off

def size : Nat → Build Size
  | 1 => pure .byte | 2 => pure .half | 4 => pure .word | 8 => pure .double
  | _ => throw "Unsupported x86-64 operand width"

def subword (bytes : Nat) : Size :=
  if bytes == 1 then .byte else if bytes == 2 then .half else .word

def extend (r : Word) (bytes : Nat) (signed : Bool := false) : Build Unit := do
  if bytes < 8 then
    unless bytes == 1 || bytes == 2 || bytes == 4 do throw "Unsupported x86-64 operand width"
    emit (.extend r (subword bytes) signed)

def parameter (ty : NativeType) : Build Slot := do
  let r ← ofExcept (argument (← get).params.size)
  modify fun s => { s with params := s.params.push ty }
  extend r ty.bytes
  save r

def loadArgs (i : Nat) : List Slot → Build Unit
  | [] => pure ()
  | x :: xs => do
    load (← ofExcept (argument i)) x
    loadArgs (i+1) xs

def invoke (name : String) (args : Array Slot) : Build Slot := do
  loadArgs 0 args.toList
  emit (.call name args.size)
  save .arg0

def call (name : String) (sig : Signature) (args : Array Slot) : Build Slot := do
  unless sig.args.size == args.size do throw s!"Wrong argument count calling '{name}'"
  modify fun s => { s with callees := s.callees.push (name, sig) }
  invoke name args

def check (p : Slot) : Build Unit := do
  let ok ← fresh
  load .lhs p
  emit (.branchZero .lhs false ok)
  emit (.call "abort" 0)
  emit (.label ok)

def ifThenElse (p : Slot) (yes no : Build Unit) : Build Unit := do
  let other ← fresh
  let done ← fresh
  load .lhs p
  emit (.branchZero .lhs true other)
  yes
  emit (.jump done)
  emit (.label other)
  no
  emit (.label done)

def choose (p : Slot) (yes no : Build Slot) : Build Slot := do
  let off ← reserve 8
  let branch (x : Build Slot) : Build Unit := do
    load .lhs (← x)
    emit (.store .double .lhs .stack off)
  ifThenElse p (branch yes) (branch no)
  return .stack off

def loop (guard : Build Slot) (body : Build Unit) : Build Unit := do
  let start ← fresh
  let done ← fresh
  emit (.label start)
  load .lhs (← guard)
  emit (.branchZero .lhs true done)
  body
  emit (.jump start)
  emit (.label done)

def counted (lo hi : Slot) (body : Slot → Build Unit) : Build Unit := do
  load .lhs lo
  let off ← reserve 8
  emit (.store .double .lhs .stack off)
  let start ← fresh
  let done ← fresh
  emit (.label start)
  load .lhs (.stack off)
  load .rhs hi
  emit (.branchAtLeast done)
  body (.stack off)
  load .lhs (.stack off)
  emit (.offset .lhs .lhs 1)
  emit (.store .double .lhs .stack off)
  emit (.jump start)
  emit (.label done)

def offset (ty : NativeType) (p i : Slot) : Build Slot := do
  load .lhs p
  load .rhs i
  emit (.index .lhs .lhs .rhs (← size ty.bytes))
  save .lhs

/-- Frame addresses fit a signed 32-bit displacement. A stack value may itself
contain a pointer, so only a known address can use the displacement directly. -/
def directOffset : Slot → Option Nat
  | .address off => if off < 2 ^ 31 then some off else none
  | _ => none

def addressBase : Option Nat → Word
  | some _ => .stack
  | none => .rhs

def prepareAddress (p : Slot) : Option Nat → Build Unit
  | some _ => pure ()
  | none => load .rhs p

def read (ty : NativeType) (p : Slot) : Build Slot := do
  let off := directOffset p
  prepareAddress p off
  emit (.load (← size ty.bytes) .lhs (addressBase off) (off.getD 0))
  save .lhs

def store (ty : NativeType) (p v : Slot) : Build Unit := do
  let off := directOffset p
  prepareAddress p off
  load .lhs v
  emit (.store (← size ty.bytes) .lhs (addressBase off) (off.getD 0))

def convert (src dst : Cde.Scalar) (a : Slot) : Build Slot := do
  if src == dst then return a
  if let (.int k, .int l) := (src, dst) then
    load .lhs a
    if k.isSigned && k.width < l.width then extend .lhs (k.width / 8) true
    extend .lhs (l.width / 8)
    return ← save .lhs
  invoke "lean_gen_cast" #[.literal (Runtime.scalarTag src), .literal (Runtime.scalarTag dst), a]

def fp (k : Cde.Scalar) (op : Runtime.FloatOp) (a b : Slot) : Build Slot :=
  invoke (if k == .f32 then "lean_gen_f32" else "lean_gen_f64") #[.literal op.tag, a, b]

def prepare (ty : NativeType) (signed : Bool) : Build Unit := do
  if signed then
    extend .lhs ty.bytes true
    extend .rhs ty.bytes true

def binaryCore (ty : NativeType) (op : Binary) : Build Unit := do
  prepare ty (op matches .sdiv | .srem)
  emit <| match op with
    | .add => .index .lhs .lhs .rhs .byte
    | .sub => .sub .lhs .rhs
    | .mul => .mul .lhs .rhs
    | .udiv => .udiv
    | .sdiv => .sdiv
    | .urem => .urem
    | .srem => .srem
    | .and => .bitAnd
    | .or => .bitOr
    | .xor => .bitXor
    | .shl => .shl
    | .shr => .shr
    | .sar => .sar
  extend .lhs ty.bytes

def wideBin (ty : NativeType) (op : Binary) (a b : Slot) : Build Slot := do
  load .lhs a
  load .rhs b
  binaryCore ty op
  save .lhs

/-- These operations commute with truncation to 32 bits. Division and
remainder still need the full operand preparation in `wideBin`. -/
def wordOp? : Binary → Option Step
  | .add => some .add32
  | .sub => some .sub32
  | .mul => some .mul32
  | .and => some .and32
  | .or => some .or32
  | .xor => some .xor32
  | _ => none

def registerBin (ty : NativeType) (op : Binary) (a b : Slot) : Build Slot := do
  if ty.bytes = 4 then
    if let some inst := wordOp? op then
      load .lhs a
      load .rhs b
      emit inst
      return ← save .lhs
  wideBin ty op a b

/-- A 32-bit destination clears the upper half without a second instruction. -/
def addImmediate (ty : NativeType) (sub : Bool) (n : Nat) : Build Unit := do
  emit (.addImm sub (ty.bytes == 4) n)
  if ty.bytes < 4 then extend .lhs ty.bytes

def immediateBin (ty : NativeType) (sub : Bool) (a : Slot) (n : Nat) : Build Slot := do
  load .lhs a
  addImmediate ty sub n
  save .lhs

def bin (ty : NativeType) (op : Binary) (a b : Slot) : Build Slot :=
  match op, b with
  | .add, .literal n => if n < 2 ^ 31 then immediateBin ty false a n else registerBin ty op a b
  | .sub, .literal n => if n < 2 ^ 31 then immediateBin ty true a n else registerBin ty op a b
  | _, _ => registerBin ty op a b

def compareCore (ty : NativeType) (c : Native.Comparison) : Build Unit := do
  prepare ty (c matches .lt | .gt)
  emit (.compare (match c with
    | .eq => .eq | .below => .below | .above => .above
    | .atMost => .atMost | .lt => .lt | .gt => .gt))

def cmp (ty : NativeType) (c : Native.Comparison) (a b : Slot) : Build Slot := do
  load .lhs a
  load .rhs b
  compareCore ty c
  save .lhs

/-- Reserve the entire aligned stack frame once, including locals used by loops. -/
def function (name : String) (result : NativeType) (action : Build Slot) : Except String Function := do
  let (_, s) ← (do load .arg0 (← action) : Build Unit).run { name }
  let frame := ((s.size + 15) / 16) * 16
  let setup := if frame == 0 then [] else [Step.offset .stack .stack (-Int.ofNat frame)]
  let code := [.label name, .enter s.params.size] ++ setup ++ s.code.toList ++ [.leave, .ret]
  return ⟨name, ⟨s.params, result⟩, code, s.callees⟩

end Build

open CdeTop.Link

/-- A pure unary leaf keeps its accumulator in the first System V argument register. -/
def Leaf.unary : Term → Option (List Step)
  | .var 0 => pure []
  | .app (.app (.app (.op "mul") (.ty (.scalar .u64))) lhs) rhs => do
    unless lhs == rhs do failure
    return (← Leaf.unary lhs) ++ [.mul .arg0 .arg0]
  | .app (.app (.app (.op "add") (.ty (.scalar .u64))) x)
      (.app (.app (.op "lit") (.ty (.scalar .u64))) (.number n)) => do
    unless n < 2 ^ 31 do failure
    return (← Leaf.unary x) ++ [.offset .arg0 .arg0 n]
  | .app (.reference _ [.base .u64] .u64
      (.app (.op "argBase") (.app (.op "body") (.app (.op "ret") body)))) arg => do
    return (← Leaf.unary arg) ++ (← Leaf.unary body)
  | _ => failure

def Leaf.candidate? : Definition → Option Function
  | ⟨name, [.base .u64], .u64, .app (.op "argBase") (.app (.op "body") (.app (.op "ret") e))⟩ => do
    let code := .label name :: (← Leaf.unary e) ++ [.ret]
    return ⟨name, ⟨#[.scalar .u64], .scalar .u64⟩, code, #[]⟩
  | _ => none

/-- Check the inlined body with the same linker used by the general builder. -/
def leaf? (d : Definition) : Option Function :=
  (Leaf.candidate? d).filter fun f => (Module.check #[f]).isOk

abbrev generator : Native.Generator where
  D := Step
  literal := Build.literal
  parameter := Build.parameter
  alloc := Build.alloc
  convert := Build.convert
  fp := Build.fp
  bin := Build.bin
  cmp := Build.cmp
  offset := Build.offset
  read := Build.read
  store := Build.store
  check := Build.check
  choose := Build.choose
  ifThenElse := Build.ifThenElse
  counted := Build.counted
  loop := Build.loop
  call := Build.call
  function := Build.function
  leaf? := leaf?
  verify := @Module.verify

end LeanGen.X64
