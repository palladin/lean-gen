import LeanGen.LLVMCde

/-! Lean compiles LLVM modules with Clang and invokes their exports through a generated
C ABI runner. Each array is passed as a length and pointer.
-/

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

/-- Array elements supported by the test runner. A target index travels as a native size_t. -/
inductive InputElement where
  | scalar (kind : Cde.Scalar)
  /-- Each supplied scalar initializes a writable cell. The read-only table holds its address. -/
  | pointer (kind : Cde.Scalar)
  | index

abbrev InputElement.ty : InputElement → Cde.Ty
  | .scalar k => .scalar k
  | .pointer k => .ptr (.scalar k) .root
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

private structure Parameter where
  name : String
  element : InputElement
  writable : Bool := false

private def scalarType : Cde.Scalar → String
  | .int k => (if k.isSigned then "int" else "uint") ++ s!"{k.width}_t"
  | .f32 => "float"
  | .f64 => "double"

private def Parameter.typeName (p : Parameter) : String :=
  match p.element with
  | .scalar k => scalarType k
  | .pointer k => scalarType k ++ " *"
  | .index => "size_t"

private def parameter (name : String) (k : Cde.Scalar) : Parameter :=
  { name, element := .scalar k }

private def Parameter.reader (p : Parameter) : String :=
  let structName := s!"struct input_{p.name}"
  let (storage, allocate, writeCell) := match p.element with
    | .pointer k =>
      (s!" {scalarType k} *cells;",
        "  a->cells = calloc(a->n ? a->n : 1, sizeof *a->cells);\n  if (!a->cells) return 5;\n",
        "    a->data[i] = &a->cells[i];\n    memcpy(a->data[i], &value, sizeof value);\n")
    | _ => ("", "", "    memcpy(&a->data[i], &value, sizeof value);\n")
  let readElement := match p.element with
    | .index => "    if (fscanf(cases, \"%zu\", &a->data[i]) != 1) return 6;\n"
    | .scalar k | .pointer k =>
      s!"    uint{k.width}_t bits;\n    {scalarType k} value;\n" ++
      "    _Static_assert(sizeof bits == sizeof value, \"scalar width\");\n" ++
      s!"    if (fscanf(cases, \"%\" SCNu{k.width}, &bits) != 1) return 6;\n" ++
      "    memcpy(&value, &bits, sizeof value);\n" ++ writeCell
  let saved := if p.writable then "" else s!" {p.typeName} *saved;"
  let snapshot := if p.writable then "" else
    "  a->saved = malloc(bytes);\n  if (!a->saved) return 5;\n" ++
    "  memcpy(a->saved, a->data, a->n * sizeof *a->data);\n"
  s!"{structName} \{ size_t n; {p.typeName} *data;{saved}{storage} };\n" ++
  s!"static int lean_gen_read_{p.name}(FILE *cases, {structName} *a) \{\n" ++
  "  if (fscanf(cases, \"%zu\", &a->n) != 1) return 8;\n" ++
  "  if (a->n > 1000000 || a->n > SIZE_MAX / sizeof *a->data) return 4;\n" ++
  "  size_t bytes = (a->n ? a->n : 1) * sizeof *a->data;\n" ++
  "  a->data = malloc(bytes);\n  if (!a->data) return 5;\n" ++ allocate ++
  "  for (size_t i = 0; i < a->n; ++i) {\n" ++ readElement ++ "  }\n" ++
  snapshot ++ "  return 0;\n}\n"

private inductive Argument where
  | buffer (p : Parameter)
  | scalar (name : String) (kind : Cde.Scalar)
  | index (name : String)

private def Argument.signature : Argument → String
  | .buffer p => s!"size_t, {p.typeName}{if p.writable then "" else " const"} *"
  | .scalar _ k => scalarType k
  | .index _ => "size_t"

private def Argument.nativeTypes : Argument → List LLVM.NativeType
  | .buffer _ => [.size, .ptr]
  | .scalar _ k => [.scalar k]
  | .index _ => [.size]

private def Argument.actual : Argument → String
  | .buffer p => s!"{p.name}.n, {p.name}.n ? {p.name}.data : NULL"
  | .scalar name _ | .index name => name

private def Argument.local : Argument → String
  | .buffer p => s!"  struct input_{p.name} {p.name} = \{0};\n"
  | .scalar name k => s!"  {scalarType k} {name};\n  uint{k.width}_t {name}_bits;\n"
  | .index name => s!"  size_t {name};\n"

private def Argument.read : Argument → String
  | .buffer p => s!"  if ((err = lean_gen_read_{p.name}(cases, &{p.name})) != 0) goto cleanup;\n"
  | .scalar name k =>
    s!"  if (fscanf(cases, \"%\" SCNu{k.width}, &{name}_bits) != 1) \{ err = 6; goto cleanup; }\n" ++
    s!"  _Static_assert(sizeof {name} == sizeof {name}_bits, \"scalar width\");\n" ++
    s!"  memcpy(&{name}, &{name}_bits, sizeof {name});\n"
  | .index name => s!"  if (fscanf(cases, \"%zu\", &{name}) != 1) \{ err = 8; goto cleanup; }\n"

/-- The runner exports main. Give a hosted kernel entry a distinct link name in this executable. -/
private def kernelSymbol (name : Lean.Name) : Lean.Name :=
  if name == `main then `lean_gen_object_main else name

private def runnerSource (result : Cde.Scalar) (args : List Argument) (entryCount : Nat) : String :=
  let signature := if args.isEmpty then "void" else args |>.map Argument.signature |> String.intercalate ", "
  let arguments := args |>.map Argument.actual |> String.intercalate ", "
  let buffers := args.filterMap fun | .buffer p => some p | _ => none
  let check := buffers.filter (!·.writable) |>.map (fun p =>
    s!"  if (memcmp({p.name}.data, {p.name}.saved, {p.name}.n * sizeof *{p.name}.data)) err = 7;\n") |> String.join
  let outputs := buffers.filterMap fun p => do
    guard p.writable
    let .scalar k := p.element | none
    return s!"    printf(\" %zu\", {p.name}.n);\n    for (size_t i = 0; i < {p.name}.n; ++i) \{\n" ++
      s!"      uint{k.width}_t cell;\n      memcpy(&cell, &{p.name}.data[i], sizeof cell);\n" ++
      s!"      printf(\" %\" PRIu{k.width}, cell);\n    }\n"
  let release := buffers |>.map (fun p =>
    let cells := if p.element matches .pointer _ then s!" free({p.name}.cells);" else ""
    let saved := if p.writable then "" else s!" free({p.name}.saved);"
    s!"  free({p.name}.data);{saved}{cells}\n") |> String.join
  let t := scalarType result
  let table := s!"{t} (*const lean_gen_kernels[{entryCount}])({signature})"
  "#include <stdint.h>\n#include <stddef.h>\n#include <inttypes.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n" ++
    s!"extern {table};\n" ++
    (buffers |>.map Parameter.reader |> String.join) ++
    "static int lean_gen_run_case(FILE *cases, size_t which) {\n" ++
    (if args.isEmpty then "  (void)cases;\n" else "") ++ (args |>.map Argument.local |> String.join) ++
    s!"  int err = 0;\n  {t} result;\n  uint{result.width}_t bits;\n" ++
    (args |>.map Argument.read |> String.join) ++
    s!"  result = lean_gen_kernels[which]({arguments});\n" ++ check ++
    "  _Static_assert(sizeof result == sizeof bits, \"result width\");\n" ++
    "  memcpy(&bits, &result, sizeof bits);\n" ++
    s!"  if (!err) \{\n    printf(\"%\" PRIu{result.width}, bits);\n" ++
    String.join outputs ++ "    putchar('\\n');\n  }\n" ++
    (if args.isEmpty then "" else "cleanup:\n") ++ release ++ "  return err;\n}\n" ++
    "int main(int argc, char **argv) {\n" ++
    "  if (argc != 2) return 2;\n  FILE *cases = fopen(argv[1], \"r\");\n  if (!cases) return 3;\n" ++
    "  size_t which;\n  int scanned, err;\n" ++
    "  while ((scanned = fscanf(cases, \"%zu\", &which)) == 1) {\n" ++
    "    if (which >= sizeof lean_gen_kernels / sizeof lean_gen_kernels[0]) return 4;\n" ++
    "    if ((err = lean_gen_run_case(cases, which)) != 0) return err;\n  }\n" ++
    "  fclose(cases);\n  return scanned == EOF ? 0 : 8;\n}\n"

private def bufferArguments (params : List Parameter) (indexCount : Nat) : List Argument :=
  params.map .buffer ++ (List.range indexCount).map (fun i => .index s!"arg{i}")

/-- Use a Clang that can also link the host C ABI runner. Lake puts Lean's
bundled compiler ahead of the system compiler on PATH. -/
def clang : IO String := do
  if let some path ← IO.getEnv "CLANG" then return path
  if ← System.FilePath.pathExists "/usr/bin/clang" then return "/usr/bin/clang"
  return "clang"

structure CompilerMode where
  name : String
  flags : Array String
  target : LLVM.Target := .host

/-- Largest index representable on both the Lean host and the kernel target. -/
def CompilerMode.maxIndex (mode : CompilerMode) : Fin USize.size :=
  ⟨min (2 ^ mode.target.width.bits - 1) (USize.size - 1),
    Nat.lt_of_le_of_lt (Nat.min_le_right ..) (Nat.sub_lt USize.size_pos (by decide))⟩

def compilerModes : Array CompilerMode := #[
  { name := "O0", flags := #["-O0"] },
  { name := "O2", flags := #["-O2"] },
  { name := "sanitized", flags := #["-O1", "-g", "-fsanitize=address,undefined",
      "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"] }]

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
    (directory executable : System.FilePath) (mode : CompilerMode)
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
      throw (IO.userError s!"Kernel execution failed ({mode.name}, exit {output.exitCode})\n{output.stderr}")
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
    (mode : CompilerMode) (program : LLVM.Program) (entries : Array String) (args : List Argument)
    (encodeRequest : Array Args → String) (decode : String → IO Result) : IO (Compiled Args Result) := do
  if entries.isEmpty then throw (IO.userError "Cannot compile an empty kernel set")
  let signature : LLVM.Signature := ⟨(args.flatMap Argument.nativeTypes).toArray, .scalar result⟩
  for name in entries do
    IO.ofExcept (NativeABI.validateProcedureName name)
    unless program.any (fun f => f.decl.name == .mkSimple name && f.signature == signature) do
      throw (IO.userError s!"No kernel '{name}' matches the runner's ABI signature")
  IO.FS.createDirAll directory
  let root ← IO.FS.realPath directory
  let runDir ← reserveUnique fun id => do
    let path := root / s!"run-{id}"
    IO.FS.createDir path
    return path
  let source := runDir / "kernels.bc"
  let object := runDir / "kernels.o"
  let runner := runDir / "runner.c"
  let executable := runDir / "kernels"
  program.writeBitcode source mode.target (symbol := kernelSymbol) (dispatch := entries.map Lean.Name.mkSimple)
  IO.FS.writeFile runner (runnerSource result args entries.size)
  let compiler ← clang
  let targetFlags := if mode.target.triple.isEmpty then #[] else #["-target", mode.target.triple]
  let compile (args : Array String) := do
    let output ← IO.Process.output { cmd := compiler, args := targetFlags ++ args }
    unless output.exitCode == 0 do
      throw (IO.userError s!"Clang failed ({mode.name}) for {source}\n{output.stderr}")
  compile (mode.flags ++ #["-fverify-intermediate-code", "-Wno-override-module", "-c",
    source.toString, "-o", object.toString])
  compile (#["-std=c11", "-Wall", "-Wextra", "-Werror", "-pedantic"] ++ mode.flags ++
    #[runner.toString, object.toString, "-o", executable.toString])
  return { executable, encodeRequest, invokeMany := invoke decode encodeRequest runDir executable mode }

private def compileFunctions {Args : Type} (result : Cde.Scalar) (directory : System.FilePath)
    (mode : CompilerMode) (kernels : Array (Except String LLVM.Function)) (args : List Argument)
    (encodeRequest : Array Args → String) (dependencies : LLVM.Program := #[]) :
    IO (Compiled Args result.denote) := do
  let entries ← IO.ofExcept (kernels.mapM id)
  compileProgram result directory mode (dependencies ++ entries) (entries.map (·.decl.name.toString))
    args encodeRequest (decodeScalar result)

/-- Compile kernels sharing an array input type and a scalar result type. -/
def compileArray (directory : System.FilePath) (mode : CompilerMode)
    (input result : Cde.Scalar)
    (kernels : Array (String × (LLVMCde.ArrayArg 0 (.scalar input) →
      LLVMCde.backend.Stm .closed (.scalar result)))) :
    IO (Compiled (ArrayArgs input.denote) result.denote) :=
  let definitions := kernels |>.map fun (name, body) => LLVMCde.compileArray input result name body
  compileFunctions result directory mode definitions (bufferArguments [parameter "input" input] 0)
    (encodeTyped input)

def compileIndexedArray (directory : System.FilePath) (mode : CompilerMode)
    (input result : Cde.Scalar) (count : Nat)
    (kernels : Array (String × (LLVMCde.ArrayArg 0 (.scalar input) →
      Vector (LLVMCde.backend.Exp .closed .index) count → LLVMCde.backend.Stm .closed (.scalar result)))) :
    IO (Compiled (IndexedArgs input.denote count) result.denote) := do
  let definitions := kernels |>.map fun (name, body) => LLVMCde.compileIndexedArray input result name body
  compileFunctions result directory mode definitions (bufferArguments [parameter "input" input] count)
    (encodeIndexed input)

/-- Compile a shaped matrix kernel behind its checked flat-buffer entry point. -/
def compileMatrix (directory : System.FilePath) (mode : CompilerMode)
    (element result : Cde.Scalar) (shape : LLVMCde.MatrixShape)
    (kernels : Array (String × LLVMCde.MatrixKernel LLVMCde.backend shape element result)) :
    IO (Compiled (IndexedArgs element.denote shape.indexCount) result.denote) := do
  let definitions := kernels.map fun (name, body) => LLVMCde.compileMatrix element result shape name body
  compileFunctions result directory mode definitions (bufferArguments [parameter "input" element] shape.indexCount)
    (encodeIndexed element)

/-- Compile kernels with two independently typed array parameters. -/
def compileArrays (directory : System.FilePath) (mode : CompilerMode)
    (l r result : Cde.Scalar)
    (kernels : Array (String × (LLVMCde.ArrayArg 0 (.scalar l) → LLVMCde.ArrayArg 1 (.scalar r) →
      LLVMCde.backend.Stm .closed (.scalar result)))) :
    IO (Compiled (PairArgs l.denote r.denote) result.denote) :=
  let definitions := kernels |>.map fun (name, body) => LLVMCde.compileArrays l r result name body
  compileFunctions result directory mode definitions (bufferArguments [parameter "left" l, parameter "right" r] 0)
    (encodeArrays l r)

/-- Invoke kernels with two flat buffers and target-width indices. Additional definitions
provide callees in the same LLVM module. Only the listed kernels are dispatch entries. -/
def compileIndexedPairFunctions (directory : System.FilePath) (mode : CompilerMode)
    (l r : InputElement) (result : Cde.Scalar) (count : Nat) (kernels : Array (Except String LLVM.Function))
    (dependencies : LLVM.Program := #[]) : IO (Compiled (IndexedPairArgs l.native r.native count) result.denote) :=
  let buffers := [({ name := "left", element := l } : Parameter), { name := "right", element := r }]
  compileFunctions result directory mode kernels (bufferArguments buffers count)
    (encodeIndexedPairs l r) dependencies

def compileIndexedArrays (directory : System.FilePath) (mode : CompilerMode)
    (l r : InputElement) (result : Cde.Scalar) (count : Nat)
    (kernels : Array (String × LLVMCde.IndexedArraysKernel l.ty r.ty result count)) :
    IO (Compiled (IndexedPairArgs l.native r.native count) result.denote) := do
  let definitions := kernels.map fun (name, body) => LLVMCde.compileIndexedArrays name body
  compileIndexedPairFunctions directory mode l r result count definitions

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

/-- Compile all definitions and invoke the entry returned by the module builder. -/
def compileModule {ps : List CdeTop.Param} {r : Cde.Scalar} (directory : System.FilePath)
    (mode : CompilerMode) (program : LLVMCde.top.Module (CdeTop.Ref LLVMCde.top ps r)) :
    IO (Compiled (ProcArgs ps) r.denote) := do
  let (entry, ir) ← IO.ofExcept (LLVMCde.moduleEntry program)
  let args := ps.zipIdx.map fun (p, i) => match p with
    | .base k => Argument.scalar s!"arg{i}" k
    | .array k => Argument.buffer (parameter s!"arg{i}" k)
  compileProgram r directory mode ir #[entry] args (encodeProc ps) (decodeScalar r)

/-- Call the compiled entry with writable storage and decode the entire buffer after it returns. -/
def compileMutArray {k r : Cde.Scalar} (directory : System.FilePath) (mode : CompilerMode)
    (name : String) (p : CdeTop.MutArrayKernel k r) :
    IO (Compiled (Array k.denote) (r.denote × Array k.denote)) := do
  let f ← IO.ofExcept (LLVMCde.compileMutArray name p)
  compileProgram r directory mode #[f] #[name] [.buffer ⟨"input", .scalar k, true⟩]
    (encodeProc [.array k]) (decodeMutArray k r)

/-- Compile a standalone procedure as a single-entry module. -/
def compileProc {ps : List CdeTop.Param} {r : Cde.Scalar} (directory : System.FilePath)
    (mode : CompilerMode) (name : String) (p : LLVMCde.top.Proc ps r) :
    IO (Compiled (ProcArgs ps) r.denote) :=
  compileModule directory mode (LLVMCde.top.define name p)

end LeanGen.Testing.NativeCall
