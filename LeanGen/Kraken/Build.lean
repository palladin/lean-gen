import LeanGen.Kraken.Layout
import LeanGen.CdeTop.Link

/-! Kraken is the code representation. Functions carry just the additional information
needed to check links and expose the word-based calling convention. -/

set_option autoImplicit false

namespace LeanGen.AArch64

inductive NativeType where
  | scalar (kind : Cde.Scalar)
  | size | flag | ptr | unit
  deriving BEq, Inhabited

def NativeType.bytes : NativeType → Nat
  | .scalar k => k.width / 8
  | .size | .ptr => 8
  | .flag => 1
  | .unit => 0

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

structure Signature where
  args : Array NativeType
  result : NativeType
  deriving BEq, Inhabited

structure Function where
  name : String
  signature : Signature
  code : Program
  callees : Array (String × Signature) := #[]

abbrev Module := Array Function

def Module.program (fs : Module) : Program := fs.toList.flatMap (·.code)

private def Module.checkSignatures (fs : Module) : Except String Unit := do
  let mut seen : Std.TreeMap String Signature := {}
  for f in fs do
    NativeABI.validateProcedure f.name (f.signature.args.isEmpty && f.signature.result == .scalar .i32)
    if seen.contains f.name then throw s!"Duplicate procedure '{f.name}'"
    for (name, sig) in f.callees do
      unless seen[name]? == some sig do throw s!"Missing or incompatible callee '{name}' in '{f.name}'"
    seen := seen.insert f.name f.signature

/-- Check the signature table and the layout of the complete module.
This also covers modules assembled by hand for execution or rendering. -/
def Module.check (fs : Module) : Except String Unit := do
  fs.checkSignatures
  CodeLayout.check fs.program

theorem Module.checked_layout {fs : Module} (h : fs.check = .ok ()) :
    CodeLayout.Checked fs.program := by
  obtain ⟨_, _, out⟩ := CdeTop.exists_of_bind_eq_ok h
  exact CodeLayout.check_ok.mp out

/-- Return the emitted value only when its module passes the same checks
as the concrete runner, including cross-procedure call signatures. -/
def Module.verify {α : Type} (project : α → Module) (x : α) : Except String α :=
  (project x).check.map fun _ => x

theorem Module.verify_ok {α : Type} {project : α → Module} {x y : α} :
    Module.verify project x = .ok y ↔ x = y ∧ (project y).check = .ok () :=
  verify_result (check := fun x => (project x).check)

def instr (op : Operation .W64) : Directive := .instr ⟨.W64, op⟩

/-- Only external symbols need the platform prefix. Branch labels are local. -/
def assembly (exports : List String) (p : Program) : String :=
  let sym := fun s => if System.Platform.isOSX then "_" ++ s else s
  let body := p.map fun d => match d with
    | .label s => if exports.contains s then .label (sym s) else d
    | .instr ⟨.W64, .BL (.label s)⟩ => instr (.BL (.label (sym s)))
    | _ => d
  let globals := exports.map fun s => ".globl " ++ sym s
  String.intercalate "\n" ([".text"] ++ globals ++ [Kraken.AArch64.print body, ""])

def Module.render (fs : Module) : Except String String := do
  fs.check
  return assembly (fs.toList.map (·.name)) fs.program

def Module.writeAssembly (fs : Module) (path : System.FilePath) : IO Unit := do
  IO.FS.writeFile path (← IO.ofExcept fs.render)

/-- All live values survive calls and branches. A local address is recomputed from
the fixed frame base and cannot outlive its region. -/
inductive Slot where
  | literal (bits : Nat)
  | stack (offset : Nat)
  | address (offset : Nat)
  deriving Inhabited

structure BuildState where
  name : String
  code : Array Directive := #[]
  size : Nat := 0
  nextLabel : Nat := 0
  dimensions : Array Slot := #[]
  formals : Std.HashMap String Slot := {}
  params : Array NativeType := #[]
  callees : Array (String × Signature) := #[]

abbrev Build := StateT BuildState (Except String)

def reg (r : XReg) : RegOrZr .W64 := .low (.reg r) .W64
def base (r : XReg) : RegOrSp .W64 := .low (.reg r) .W64
def shift (r : XReg) : ShiftRegExpr .W64 := ⟨reg r, 0, .LSL⟩
def mem (r : RegOrSp .W64) (off : Nat := 0) : AddrExpr := ⟨r, Int64.ofNat off⟩

def argReg (i : Nat) : Except String XReg := do
  let some r := (#[.X0, .X1, .X2, .X3, .X4, .X5, .X6, .X7] : Array XReg)[i]?
    | throw "AArch64 kernels support up to eight argument words"
  return r

def constant (r : XReg) (n : Nat) : Program := Id.run do
  let mut p := [instr (.MOVZ (reg r) (.int64 (.ofNat (n % 65536))) .LSL0)]
  for s in ([.LSL16, .LSL32, .LSL48] : List (MovShift .W64)) do
    let chunk := (n >>> s.toNat) % 65536
    if chunk != 0 then p := p ++ [instr (.MOVK (reg r) (.int64 (.ofNat chunk)) s)]
  return p

namespace Build

def push (d : Directive) : Build Unit := modify fun s => { s with code := s.code.push d }
def emit (op : Operation .W64) : Build Unit := push (instr op)
def emit32 (op : Operation .W32) : Build Unit := push (.instr ⟨.W32, op⟩)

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
  -- Unsigned scaled LDR/STR offsets have twelve bits.
  if size > 32768 then throw "Kernel stack frame exceeds 32 KiB"
  modify fun s => { s with size }
  return off

def alloc (ty : NativeType) (count : Nat) : Build Slot := do
  return .address (← reserve (ty.bytes * count))

def load (r : XReg) : Slot → Build Unit
  | .literal n => (constant r n).forM push
  | .stack off => emit (.LDR (reg r) (.addr (mem .SP off)))
  | .address off => do
    emit (.ADD_e (base r) .SP (Int64.ofNat (off % 4096)))
    if off ≥ 4096 then
      emit (.ADD_e (base r) (base r) (.imm ⟨.int64 (.ofNat (off / 4096)), .S12⟩))

def save (r : XReg) : Build Slot := do
  let off ← reserve 8
  emit (.STR (reg r) (mem .SP off))
  return .stack off

def narrow (r : XReg) (width : Nat) : Build Unit := do
  if width < 64 then emit (.UBFM (reg r) (reg r) 0 (width - 1))

def parameter (ty : NativeType) : Build Slot := do
  let r ← ofExcept (argReg (← get).params.size)
  modify fun s => { s with params := s.params.push ty }
  narrow r (ty.bytes * 8)
  save r

/-- Load the argument words in signature order, starting at register i. -/
def loadArgs (i : Nat) : List Slot → Build Unit
  | [] => pure ()
  | x :: xs => do
    load (← ofExcept (argReg i)) x
    loadArgs (i+1) xs

def invoke (name : String) (args : Array Slot) : Build Slot := do
  loadArgs 0 args.toList
  emit (.BL (.label name))
  save .X0

def call (name : String) (sig : Signature) (args : Array Slot) : Build Slot := do
  unless sig.args.size == args.size do throw s!"Wrong argument count calling '{name}'"
  modify fun s => { s with callees := s.callees.push (name, sig) }
  invoke name args

def check (p : Slot) : Build Unit := do
  let ok ← fresh
  load .X9 p
  emit (.CBNZ .X9 (.label ok))
  emit (.BL (.label "abort"))
  push (.label ok)

def ifThenElse (p : Slot) (yes no : Build Unit) : Build Unit := do
  let other ← fresh
  let done ← fresh
  load .X9 p
  emit (.CBZ .X9 (.label other))
  yes
  emit (.B (.label done))
  push (.label other)
  no
  push (.label done)

def choose (p : Slot) (yes no : Build Slot) : Build Slot := do
  let off ← reserve 8
  let branch (x : Build Slot) : Build Unit := do
    load .X9 (← x)
    emit (.STR .X9 (mem .SP off))
  ifThenElse p (branch yes) (branch no)
  return .stack off

def loop (guard : Build Slot) (body : Build Unit) : Build Unit := do
  let start ← fresh
  let done ← fresh
  push (.label start)
  load .X9 (← guard)
  emit (.CBZ .X9 (.label done))
  body
  emit (.B (.label start))
  push (.label done)

def counted (lo hi : Slot) (body : Slot → Build Unit) : Build Unit := do
  load .X9 lo
  let off ← reserve 8
  emit (.STR .X9 (mem .SP off))
  let start ← fresh
  let done ← fresh
  push (.label start)
  load .X9 (.stack off)
  load .X10 hi
  emit (.SUBS_s .XZR .X9 (shift .X10))
  emit (.B_cond .CS (.label done))
  body (.stack off)
  load .X9 (.stack off)
  emit (.ADD_e .X9 .X9 1)
  emit (.STR .X9 (mem .SP off))
  emit (.B (.label start))
  push (.label done)

def frameBytes (s : BuildState) := ((s.size + 15) / 16) * 16

def adjustStack (size : Nat) : Program :=
  (if size ≥ 4096 then
    [instr (.SUB_e .SP .SP (.imm ⟨.int64 (.ofNat (size / 4096)), .S12⟩))]
   else []) ++
  (if size % 4096 != 0 then [instr (.SUB_e .SP .SP (Int64.ofNat (size % 4096)))] else [])

def prologue (name : String) (s : BuildState) : Program :=
  [.label name, instr (.STP .X29 .X30 ⟨.SP, .imm ⟨.int64 (-16), some .Pre⟩⟩),
   instr (.ADD_e .X29 .SP 0)] ++ adjustStack (frameBytes s)

def epilogue : Program :=
  [instr (.ADD_e .SP .X29 0),
   instr (.LDP .X29 .X30 ⟨.SP, .imm ⟨16, some .Post⟩⟩), instr (.RET .X30)]

/-- Allocate the entire frame on entry, including locals used by loops. -/
def finish (name : String) (result : NativeType) (s : BuildState) : Function :=
  ⟨name, ⟨s.params, result⟩, prologue name s ++ s.code.toList ++ epilogue, s.callees⟩

def function (name : String) (result : NativeType) (action : Build Slot) : Except String Function := do
  let (_, s) ← (do load .X0 (← action) : Build Unit).run { name }
  CodeLayout.verify Function.code (finish name result s)

theorem function_layout {name : String} {ty : NativeType} {action : Build Slot} {f : Function}
    (h : function name ty action = .ok f) : CodeLayout.Checked f.code := by
  unfold function at h
  obtain ⟨_, _, out⟩ := CdeTop.exists_of_bind_eq_ok h
  exact (CodeLayout.verify_ok.mp out).2

end Build
end LeanGen.AArch64
