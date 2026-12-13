import LeanGen.Kraken.Target

/-! Compile each batch with a small Kraken adapter for the isolated Lean test
process. Inputs, expected values, shrinking and result decoding stay in Lean. -/

set_option autoImplicit false

namespace LeanGen.Testing.NativeCall

/-- A read-only array parameter. Its length is derived from its payload. -/
structure ArrayArgs (α : Type) where
  kernel : Nat
  values : Array α
  deriving Repr

def ArrayArgs.ofList {α : Type} (kernel : Nat) (values : List α) : ArrayArgs α :=
  { kernel, values := values |>.toArray }

@[simp] theorem ArrayArgs.ofList_values_toList {α : Type} (kernel : Nat) (values : List α) :
    (ofList kernel values).values.toList = values := by simp [ofList]

structure PairArgs (α : Type) (β : Type := α) where
  kernel : Nat
  left : Array α
  right : Array β
  deriving Repr

def PairArgs.ofLists {α β : Type} (kernel : Nat) (input : List α × List β) : PairArgs α β :=
  ⟨kernel, input.1.toArray, input.2.toArray⟩

private def encodeArray {α : Type} (format : α → String) (xs : Array α) : String :=
  let values := xs |>.toList |>.map (fun x => " " ++ format x) |> String.join
  s!" {xs.size}{values}"

/-- Each scalar travels as its unsigned bit pattern, independent of signedness and precision. -/
private def encodeTyped (k : Cde.Scalar) (args : Array (ArrayArgs k.denote)) : String :=
  args |>.toList |>.map (fun a => s!"{a.kernel}{encodeArray (toString ∘ k.toBits) a.values}\n")
    |> String.join

private def encodeArrays (l r : Cde.Scalar) (args : Array (PairArgs l.denote r.denote)) : String :=
  args |>.toList |>.map (fun a =>
    s!"{a.kernel}{encodeArray (toString ∘ l.toBits) a.left}{encodeArray (toString ∘ r.toBits) a.right}\n")
    |> String.join

/-- Array data and the target-width indices of the kernel. -/
structure Indexed (Args : Type) (count : Nat) where
  buffers : Args
  indices : Vector USize count
  deriving Repr

abbrev IndexedArgs (α : Type) := Indexed (ArrayArgs α)
abbrev IndexedPairArgs (α β : Type) := Indexed (PairArgs α β)

private def encodeWithIndices {Args : Type} {count : Nat} (buffers : Args → String)
    (args : Array (Indexed Args count)) : String :=
  args |>.toList |>.map (fun a =>
    let fields := a.indices.toList |>.map (fun i => " " ++ toString i.toNat) |> String.join
    buffers a.buffers ++ fields ++ "\n") |> String.join

private def encodeIndexed (k : Cde.Scalar) {count : Nat} (args : Array (IndexedArgs k.denote count)) :
    String :=
  encodeWithIndices (fun a => s!"{a.kernel}{encodeArray (toString ∘ k.toBits) a.values}") args

/-- Array elements supported by the test runner. Indices use Lean's native `USize`. -/
inductive InputElement where
  | scalar (kind : Cde.Scalar)
  /-- Each supplied scalar initializes a writable cell. The read-only table holds its address. -/
  | pointer (kind : Cde.Scalar)
  | index

abbrev InputElement.ty : InputElement → Cde.Ty
  | .scalar k => .scalar k
  | .pointer k => .ptr (.scalar k) .empty
  | .index => .index

instance (e : InputElement) : Cde.IsBase e.ty := by
  cases e <;> infer_instance

abbrev InputElement.native : InputElement → Type
  | .scalar k | .pointer k => k.denote
  | .index => USize

private def InputElement.encode (e : InputElement) : e.native → String :=
  match e with
  | .scalar k | .pointer k => toString ∘ k.toBits
  | .index => toString ∘ USize.toNat

private def encodeIndexedPairs (l r : InputElement) {count : Nat}
    (args : Array (IndexedPairArgs l.native r.native count)) : String :=
  encodeWithIndices (fun a =>
    s!"{a.kernel}{encodeArray l.encode a.left}{encodeArray r.encode a.right}") args

private def decodeScalar (k : Cde.Scalar) (field : String) : IO k.denote := do
  let some bits := field.toNat? | throw (IO.userError s!"Invalid scalar bits from kernel: {field}")
  unless bits < 2 ^ k.width do
    throw (IO.userError s!"Kernel result exceeds {k.width} bits: {field}")
  return k.ofBits bits

private def decodeMutArray (k r : Cde.Scalar) (line : String) : IO (r.denote × Array k.denote) := do
  let result :: length :: cells := line.splitOn " "
    | throw (IO.userError "Missing mutable buffer result")
  unless length.toNat? == some cells.length do
    throw (IO.userError s!"Invalid mutable buffer length: {length}, received {cells.length} cells")
  return (← decodeScalar r result, ← cells.toArray.mapM (decodeScalar k))

private inductive Argument where
  | buffer (element : InputElement) (writable : Bool := false)
  | scalar (kind : Cde.Scalar)
  | index

private def Argument.nativeTypes : Argument → List Native.NativeType
  | .buffer .. => [.size, .ptr]
  | .scalar k => [.scalar k]
  | .index => [.size]

private def bufferArguments (elements : List InputElement) (indexCount : Nat) : List Argument :=
  elements.map (fun k => .buffer k) ++ List.replicate indexCount .index

open AArch64

/-- Each buffer consumes two argument words, even for an empty array. -/
private def Argument.schema : Argument → Nat
  | .index => 8
  | .scalar k => k.width / 8
  | .buffer ty writable =>
    let element := match ty with
      | .index => 8
      | .scalar k => k.width / 8
      | .pointer k => 64 + k.width / 8
    16 + element + (if writable then 32 else 0)

private def objectName (name : String) : String :=
  if name == "main" then "lean_gen_object_main" else name

/-- Translate table entries between frame offsets and actual addresses. -/
private def fixTable (i : Nat) (restore : Bool) : Program :=
  let loop := s!".L_table_{i}_{restore}"
  let done := loop ++ "_done"
  [instr (.LDR .X9 (.addr (mem .X19 (i * 8)))),
   instr (.CBZ .X9 (.label done)),
   instr (.LDR .X10 (.addr (mem .X19 (i * 8 + 8)))),
   instr (.ADD_s .X10 .X19 (shift .X10)), .label loop,
   instr (.LDR .X11 (.addr (mem .X10))),
   instr (if restore then .SUB_s .X11 .X11 (shift .X19) else .ADD_s .X11 .X11 (shift .X19)),
   instr (.STR .X11 (mem .X10)),
   instr (.ADD_e .X10 .X10 8),
   instr (.SUB_e .X9 .X9 1),
   instr (.CBNZ .X9 (.label loop)), .label done]

/-- Lean's 64-bit scalar array has a header, size and capacity before the data.
Keep the frame in callee-saved x19, dispatch on x12, and return the owned object. -/
private def armAdapter (args : List Argument) (entries : Array String) : Except String Program := do
  let schema := args.foldr (fun a n => a.schema + n * 256) 0
  let mut code := [.label "lean_gen_layout"] ++ constant .X0 schema ++
    [instr (.RET .X30), .label "lean_gen_apply",
     instr (.STP .X19 .X30 ⟨.SP, .imm ⟨.int64 (-16), some .Pre⟩⟩),
     instr (.ADD_e .X19 .X1 24), instr (.ADD_e .X12 .X0 0)]
  let mut restore := []
  let mut i := 0
  for a in args do
    let r ← argReg i
    code := code ++ [instr (.LDR (reg r) (.addr (mem .X19 (8 * i))))]
    if let .buffer ty _ := a then
      if ty matches .pointer _ then
        code := code ++ fixTable i false
        restore := restore ++ fixTable i true
      i := i + 1
      let ptr ← argReg i
      let done := s!".L_arg_{i}"
      code := code ++ [instr (.LDR (reg ptr) (.addr (mem .X19 (8 * i)))),
        instr (.CBZ (reg ptr) (.label done)),
        instr (.ADD_s (reg ptr) .X19 (shift ptr)), .label done]
    i := i + 1
  for entry in entries, j in [0:entries.size] do
    let next := s!".L_select_{j}"
    code := code ++ [instr (.CBNZ .X12 (.label next)), instr (.BL (.label (objectName entry))),
      instr (.B (.label ".L_result")), .label next, instr (.SUB_e .X12 .X12 1)]
  return code ++ [instr (.MOVZ .X0 4 .LSL0), instr (.BL (.label "exit")), .label ".L_result"] ++
    restore ++ [instr (.STR .X0 (mem .X19)), instr (.SUB_e .X0 .X19 24),
    instr (.LDP .X19 .X30 ⟨.SP, .imm ⟨16, some .Post⟩⟩), instr (.RET .X30)]

/-- The x86-64 adapter keeps the payload base in r15 and the dispatch index in
r14. Table entries refer to byte offsets until the kernel is called. -/
private def fixX64Table (i : Nat) (restore : Bool) : List X64.Step :=
  let loop := s!".L_table_{i}_{restore}"
  let done := loop ++ "_done"
  [.load .double .lhs .payload (i * 8), .branchZero .lhs true done,
   .load .double .rhs .payload (i * 8 + 8), .index .rhs .payload .rhs .byte,
   .label loop, .load .double .tmp .rhs 0,
   if restore then .sub .tmp .payload else .index .tmp .tmp .payload .byte,
   .store .double .tmp .rhs 0, .offset .rhs .rhs 8, .offset .lhs .lhs (-1),
   .branchZero .lhs false loop, .label done]

private def x64Adapter (args : List Argument) (entries : Array String) :
    Except String (List X64.Step) := do
  let schema := args.foldr (fun a n => a.schema + n * 256) 0
  let mut code : List X64.Step :=
    [.label "lean_gen_layout", .literal .arg0 schema, .ret, .label "lean_gen_apply",
     .enter 2, .offset .payload .arg1 24, .offset .selector .arg0 0]
  let mut restore := []
  let mut i := 0
  for a in args do
    let r ← X64.argument i
    code := code ++ [.load .double r .payload (8 * i)]
    if let .buffer ty _ := a then
      if ty matches .pointer _ then
        code := code ++ fixX64Table i false
        restore := restore ++ fixX64Table i true
      i := i + 1
      let ptr ← X64.argument i
      let done := s!".L_arg_{i}"
      code := code ++ [.load .double ptr .payload (8 * i), .branchZero ptr true done,
        .index ptr .payload ptr .byte, .label done]
    i := i + 1
  for entry in entries, j in [0:entries.size] do
    let next := s!".L_select_{j}"
    code := code ++ [.branchZero .selector false next, .call (objectName entry) i,
      .jump ".L_result", .label next, .offset .selector .selector (-1)]
  return code ++ [.literal .arg0 4, .call "exit" 1, .label ".L_result"] ++ restore ++
    [.store .double .arg0 .payload 0, .offset .arg0 .payload (-24), .leave, .ret]

private def exports {D : Type} (fs : Native.Module D) : List String :=
  ["lean_gen_layout", "lean_gen_apply"] ++ fs.toList.map (objectName ·.name)

private def renderBatch : (target : NativeTarget) → Native.Module target.compiler.D →
    Native.Module target.compiler.D → List Argument → Array String → IO String
  | .aarch64, fs, imports, args, entries => do
    IO.ofExcept (AArch64.Module.check (imports ++ fs))
    let code := (AArch64.Module.program fs).map fun d => match d with
      | .label "main" => .label (objectName "main")
      | .instr ⟨.W64, .BL (.label "main")⟩ => instr (.BL (.label (objectName "main")))
      | _ => d
    return AArch64.assembly (exports fs) (code ++ (← IO.ofExcept (armAdapter args entries)))
  | .x86_64, fs, imports, args, entries => do
    IO.ofExcept (X64.Module.checkWithImports fs imports)
    let code := (Native.Module.directives fs).map fun d => match d with
      | .label "main" => .label (objectName "main")
      | .call "main" n => .call (objectName "main") n
      | _ => d
    X64.assembly (exports fs) (code ++ (← IO.ofExcept (x64Adapter args entries)))

structure Runner where
  target : NativeTarget
  linkArgs : Array String

abbrev Runner.compiler (runner : Runner) := runner.target.compiler

def Runner.name (runner : Runner) := toString runner.target

def Runner.maxIndex (_ : Runner) : Fin USize.size :=
  ⟨USize.size - 1, Nat.sub_lt USize.size_pos (by decide)⟩

def runner : IO Runner := do
  let target ← IO.ofExcept NativeTarget.host
  -- Lake places the Lean runner and runtime objects under build/ir.
  -- Kraken supplies the kernel and its calling adapter as native assembly.
  let localBuild := (← IO.currentDir) / ".lake" / "build" / "ir"
  let adjacent := (← IO.appDir) / ".." / "ir"
  let root := if ← (adjacent / "LeanGenRunner.c.o.export").pathExists then adjacent else localBuild
  let files := #["LeanGenRunner", "LeanGen/Kraken/Runtime", "LeanGen/Cde/Scalar"]
  let objects ← files.mapM fun name => do
    let obj := root / (name ++ ".c.o.export")
    unless ← obj.pathExists do throw <| IO.userError s!"Missing Lean runner object {obj}"
    return obj.toString
  -- Linux leanc selects shared linking but leaves the runtime library to
  -- the caller. Record its path so a failing executable can be replayed directly.
  let mut linkArgs := #["-leanshared"] ++ objects
  if System.Platform.isLinux then
    let lib ← IO.Process.run { cmd := "lean", args := #["--print-libdir"] }
    linkArgs := linkArgs ++ #["-lleanshared", "-Xlinker", "-rpath", "-Xlinker", lib.trimAscii.toString]
  return ⟨target, linkArgs⟩

/-- Compiled native code with a typed batch invocation. All execution is managed by Lean
IO. Each call uses a file to avoid pipe backpressure for large random batches. -/
structure Compiled (Args Result : Type) where
  executable : System.FilePath
  /-- Serialize a replay with the same ABI and bit patterns used by this executable. -/
  encodeRequest : Array Args → String
  invokeMany : Array Args → IO (Array Result)

/-- Exclusive creation decides ownership even when tasks or processes pick the same name. -/
private def reserveUnique {α : Type} (create : Nat → IO α) : IO α := do
  let mut id ← IO.monoNanosNow
  repeat
    try return ← create id
    catch
      | .alreadyExists .. => id := id + 1
      | err => throw err

private def invoke {Args Result : Type} (decode : String → IO Result) (encodeRequest : Array Args → String)
    (directory executable : System.FilePath) (runner : Runner)
    (args : Array Args) : IO (Array Result) := do
  let request ← reserveUnique fun id => do
    let path := directory / s!"call-{id}.txt"
    IO.FS.withFile path .writeNew fun handle => do
      args |> encodeRequest |> handle.putStr
      handle.flush
    return path
  let results ← try
    let output ← IO.Process.output { cmd := executable.toString, args := #[request.toString] }
    unless output.exitCode == 0 do
      throw (IO.userError s!"Kernel execution failed ({runner.name}, exit {output.exitCode})\n{output.stderr}")
    let lines := (output.stdout.splitOn "\n").filter (!·.isEmpty)
    let results ← lines.toArray.mapM decode
    unless results.size == args.size do
      throw (IO.userError s!"Kernel returned {results.size} results for {args.size} inputs")
    pure results
  catch err =>
    throw (IO.userError s!"{err}\nExecutable: {executable}\nRequest: {request}")
  IO.FS.removeFile request
  return results

/-- Every handle owns a distinct source and executable under `directory`.
Failed invocations retain the exact request beside that executable for replay. -/
private def compileProgram {Args Result : Type} (result : Cde.Scalar) (directory : System.FilePath)
    (runner : Runner) (program : Native.Module runner.compiler.D) (entries : Array String) (args : List Argument)
    (encodeRequest : Array Args → String) (decode : String → IO Result) : IO (Compiled Args Result) := do
  if entries.isEmpty then throw (IO.userError "Cannot compile an empty kernel set")
  let signature : Native.Signature := ⟨(args.flatMap Argument.nativeTypes).toArray, .scalar result⟩
  for name in entries do
    IO.ofExcept (NativeABI.validateProcedureName name)
    unless program.any (fun f => f.name == name && f.signature == signature) do
      throw (IO.userError s!"No kernel '{name}' matches the runner's ABI signature")
  IO.FS.createDirAll directory
  let root ← IO.FS.realPath directory
  let runDir ← reserveUnique fun id => do
    let path := root / s!"run-{id}"
    IO.FS.createDir path
    return path
  let source := runDir / "kernels.s"
  let executable := runDir / "kernels"
  IO.FS.writeFile source (← renderBatch runner.target program #[] args entries)
  let linked ← IO.Process.output { cmd := "leanc", args := runner.linkArgs ++
    #[source.toString, "-o", executable.toString] }
  unless linked.exitCode == 0 do
    throw (IO.userError s!"Assembly or linking failed for {source}\n{linked.stderr}")
  return { executable, encodeRequest, invokeMany := invoke decode encodeRequest runDir executable runner }

private def compileFunctions {Args : Type} (result : Cde.Scalar) (directory : System.FilePath)
    (runner : Runner) (kernels : Array (Except String (Native.Function runner.compiler.D))) (args : List Argument)
    (encodeRequest : Array Args → String) (dependencies : Native.Module runner.compiler.D := #[]) :
    IO (Compiled Args result.denote) := do
  let entries ← IO.ofExcept (kernels.mapM id)
  compileProgram result directory runner (dependencies ++ entries) (entries.map (·.name))
    args encodeRequest (decodeScalar result)

/-- Assemble a batch of already constructed Kraken functions. The same ABI
check and array adapter apply to generated and handwritten entries. -/
def compileArrayModule (directory : System.FilePath) (runner : Runner)
    (input result : Cde.Scalar) (entries : Native.Module runner.compiler.D) :
    IO (Compiled (ArrayArgs input.denote) result.denote) :=
  compileProgram result directory runner entries (entries.map (·.name))
    (bufferArguments [.scalar input] 0) (encodeTyped input) (decodeScalar result)

/-- Compile kernels sharing an array input type and a scalar result type. -/
def compileArray (directory : System.FilePath) (runner : Runner)
    (input result : Cde.Scalar)
    (kernels : Array (String × (runner.compiler.ArrayArg 0 (.scalar input) →
      runner.compiler.backend.Stm .empty (.scalar result)))) :
    IO (Compiled (ArrayArgs input.denote) result.denote) := do
  let entries ← IO.ofExcept <| kernels.mapM fun (name, body) =>
    runner.compiler.compileArray input result name body
  compileArrayModule directory runner input result entries

def compileIndexedArray (directory : System.FilePath) (runner : Runner)
    (input result : Cde.Scalar) (count : Nat)
    (kernels : Array (String × (runner.compiler.ArrayArg 0 (.scalar input) →
      Vector (runner.compiler.backend.Exp .empty .index) count → runner.compiler.backend.Stm .empty (.scalar result)))) :
    IO (Compiled (IndexedArgs input.denote count) result.denote) := do
  let definitions := kernels |>.map fun (name, body) => runner.compiler.compileIndexedArray input result name body
  compileFunctions result directory runner definitions (bufferArguments [.scalar input] count)
    (encodeIndexed input)

/-- Compile a shaped matrix kernel behind its checked flat-buffer entry point. -/
def compileMatrix (directory : System.FilePath) (runner : Runner)
    (element result : Cde.Scalar) (shape : Native.Generator.MatrixShape)
    (kernels : Array (String × Native.Generator.MatrixKernel runner.compiler.backend shape element result)) :
    IO (Compiled (IndexedArgs element.denote shape.indexCount) result.denote) := do
  let definitions := kernels.map fun (name, body) => runner.compiler.compileMatrix element result shape name body
  compileFunctions result directory runner definitions (bufferArguments [.scalar element] shape.indexCount)
    (encodeIndexed element)

/-- Compile kernels with two independently typed array parameters. -/
def compileArrays (directory : System.FilePath) (runner : Runner)
    (l r result : Cde.Scalar)
    (kernels : Array (String × (runner.compiler.ArrayArg 0 (.scalar l) → runner.compiler.ArrayArg 1 (.scalar r) →
      runner.compiler.backend.Stm .empty (.scalar result)))) :
    IO (Compiled (PairArgs l.denote r.denote) result.denote) :=
  let definitions := kernels |>.map fun (name, body) => runner.compiler.compileArrays l r result name body
  compileFunctions result directory runner definitions (bufferArguments [.scalar l, .scalar r] 0)
    (encodeArrays l r)

/-- Invoke kernels with two flat buffers and target-width indices. Additional definitions
provide callees in the same Kraken program. Only the listed kernels are dispatch entries. -/
def compileIndexedPairFunctions (directory : System.FilePath) (runner : Runner)
    (l r : InputElement) (result : Cde.Scalar) (count : Nat) (kernels : Array (Except String (Native.Function runner.compiler.D)))
    (dependencies : Native.Module runner.compiler.D := #[]) : IO (Compiled (IndexedPairArgs l.native r.native count) result.denote) :=
  compileFunctions result directory runner kernels (bufferArguments [l, r] count)
    (encodeIndexedPairs l r) dependencies

def compileIndexedArrays (directory : System.FilePath) (runner : Runner)
    (l r : InputElement) (result : Cde.Scalar) (count : Nat)
    (kernels : Array (String × runner.compiler.IndexedArraysKernel l.ty r.ty result count)) :
    IO (Compiled (IndexedPairArgs l.native r.native count) result.denote) := do
  let definitions := kernels.map fun (name, body) => runner.compiler.compileIndexedArrays name body
  compileIndexedPairFunctions directory runner l r result count definitions

/-- The native input for one selected entry: a value for one argument, a tuple for several. -/
abbrev ProcArgs := CdeTop.ProcArgs

private def encodeParam : (p : CdeTop.Param) → p.Input → String
  | .base k, x => " " ++ toString (k.toBits x)
  | .array k, xs => encodeArray (toString ∘ k.toBits) xs

private def encodeFields : (ps : List CdeTop.Param) → ProcArgs ps → String
  | [], () => ""
  | [p], x => encodeParam p x
  | p :: q :: ps, (x, xs) => encodeParam p x ++ encodeFields (q :: ps) xs

/-- Encode each call in parameter order, using the declared width of every scalar. -/
private def encodeProc (ps : List CdeTop.Param) (cases : Array (ProcArgs ps)) : String :=
  cases |>.toList |>.map (fun xs => "0" ++ encodeFields ps xs ++ "\n") |> String.join

private def procArguments (ps : List CdeTop.Param) : List Argument :=
  ps.map fun p => match p with
    | .base k => .scalar k
    | .array k => .buffer (.scalar k)

/-- Link writable kernels with one shared calling convention. Imported
signatures are checked but the host supplies their implementations. -/
def renderWritable (target : NativeTarget) (ps : List CdeTop.Param) (k r : Cde.Scalar)
    (fs : Native.Module target.compiler.D) (imports : Native.Module target.compiler.D := #[]) :
    IO String := do
  let args := procArguments ps ++ [.buffer (.scalar k) true]
  let signature : Native.Signature := ⟨(args.flatMap Argument.nativeTypes).toArray, .scalar r⟩
  unless !fs.isEmpty && fs.all (·.signature == signature) && imports.all (·.code.isEmpty) do
    throw <| IO.userError "Invalid writable kernel signature or import"
  renderBatch target fs imports args (fs.map (·.name))

/-- Compile all definitions and invoke the entry returned by the module builder. -/
def compileModule {ps : List CdeTop.Param} {r : Cde.Scalar} (directory : System.FilePath)
    (runner : Runner) (program : runner.compiler.top.Module (CdeTop.Ref runner.compiler.top ps r)) :
    IO (Compiled (ProcArgs ps) r.denote) := do
  let (entry, fs) ← IO.ofExcept (runner.compiler.moduleEntry program)
  compileProgram r directory runner fs #[entry] (procArguments ps) (encodeProc ps) (decodeScalar r)

abbrev CompiledProc (ps : List CdeTop.Param) (r : Cde.Scalar) : Option Cde.Scalar → Type
  | none => Compiled (ProcArgs ps) r.denote
  | some k => Compiled (ProcArgs (ps ++ [.array k])) (r.denote × Array k.denote)

/-- On a write, pass the caller's final array and observe its entire contents on return. -/
def compileProc {ps : List CdeTop.Param} {r : Cde.Scalar} {w : Option Cde.Scalar}
    (directory : System.FilePath) (runner : Runner) (name : String)
    (p : runner.compiler.top.Proc ps r w) :
    IO (CompiledProc ps r w) := do
  match (dependent := true) w with
  | none => compileModule directory runner (runner.compiler.top.define name p)
  | some k =>
    let f ← IO.ofExcept (runner.compiler.compileProc name p)
    compileProgram r directory runner #[f] #[name] (procArguments ps ++ [.buffer (.scalar k) true])
      (encodeProc (ps ++ [.array k])) (decodeMutArray k r)

/-- A checked single-buffer procedure has no inputs before the writable argument. -/
def compileMutArray {k r : Cde.Scalar} (directory : System.FilePath) (runner : Runner)
    (name : String) (p : CdeTop.MutArrayKernel k r) :
    IO (Compiled (Array k.denote) (r.denote × Array k.denote)) :=
  compileProc directory runner name (p.proc runner.compiler.top)

end LeanGen.Testing.NativeCall
