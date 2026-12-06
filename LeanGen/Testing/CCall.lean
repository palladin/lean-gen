import LeanGen.CCde

/-! A typed process-based C invocation adapter, generated and controlled by Lean.
Each read-only array is passed as a length and pointer. This module contains
transport and compilation only; it contains no kernel algorithm or test oracle.
-/

set_option autoImplicit false

namespace LeanGen.Testing.CCall

/-- A read-only array parameter. Its length is derived from its payload. -/
structure ArrayArgs (α : Type) where
  kernel : Nat
  values : Array α
  deriving Repr

def ArrayArgs.ofList {α : Type} (kernel : Nat) (values : List α) : ArrayArgs α :=
  { kernel, values := values |>.toArray }

abbrev U32ArrayArgs := ArrayArgs UInt32
abbrev U32ArrayArgs.ofList := @ArrayArgs.ofList UInt32

@[simp] theorem U32ArrayArgs.ofList_values_toList (kernel : Nat) (values : List UInt32) :
    (values |> ofList kernel |>.values |>.toList) = values := by simp [ofList, ArrayArgs.ofList]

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
def encodeTyped (k : Cde.Scalar) (args : Array (ArrayArgs k.denote)) : String :=
  args |>.toList |>.map (fun a => s!"{a.kernel}{encodeArray (toString ∘ k.toBits) a.values}\n")
    |> String.join

def encodeArrays (l r : Cde.Scalar) (args : Array (PairArgs l.denote r.denote)) : String :=
  args |>.toList |>.map (fun a =>
    s!"{a.kernel}{encodeArray (toString ∘ l.toBits) a.left}{encodeArray (toString ∘ r.toBits) a.right}\n")
    |> String.join

/-- Array data and the runtime size_t operands of the kernel. -/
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

def encodeIndexed (k : Cde.Scalar) {count : Nat} (args : Array (IndexedArgs k.denote count)) :
    String :=
  encodeWithIndices (fun a => s!"{a.kernel}{encodeArray (toString ∘ k.toBits) a.values}") args

/-- Array elements supported by the C transport. A target index travels as a native size_t. -/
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

def encodeIndexedPairs (l r : InputElement) {count : Nat}
    (args : Array (IndexedPairArgs l.native r.native count)) : String :=
  encodeWithIndices (fun a =>
    s!"{a.kernel}{encodeArray l.encode a.left}{encodeArray r.encode a.right}") args

abbrev encode := encodeTyped .u32

/-- Decimal replay format of the original byte/word pair entry points. -/
def encodePairs {α : Type} [ToString α] (args : Array (PairArgs α)) : String :=
  args |>.toList |>.map (fun a =>
    s!"{a.kernel}{encodeArray toString a.left}{encodeArray toString a.right}\n") |> String.join

/-- Element choices of the original homogeneous, word-returning pair API. -/
inductive Element where
  | word
  | byte

abbrev Element.scalar : Element → Cde.Scalar
  | .word => .u32
  | .byte => .u8

private def decode (k : Cde.Scalar) (text : String) : IO (Array k.denote) := do
  let mut result := #[]
  for line in text |>.splitOn "\n" do
    if line.isEmpty then continue
    let some bits := line.toNat? | throw (IO.userError s!"Invalid C scalar bits: {line}")
    unless bits < 2 ^ k.width do
      throw (IO.userError s!"C result exceeds {k.width} bits: {line}")
    result := result.push (k.ofBits bits)
  return result

private structure Parameter where
  name : String
  element : InputElement

private def Parameter.typeName (p : Parameter) : String := CCde.scalarName p.element.ty

private def parameter (name : String) (k : Cde.Scalar) : Parameter :=
  ⟨name, .scalar k⟩

private def Parameter.reader (p : Parameter) : String :=
  let structName := s!"struct input_{p.name}"
  let (storage, allocate, writeCell) := match p.element with
    | .pointer k =>
      (s!" {CCde.scalarName (.scalar k)} *cells;",
        "  a->cells = calloc(a->n ? a->n : 1, sizeof *a->cells);\n  if (!a->cells) return 5;\n",
        "    a->data[i] = &a->cells[i];\n    memcpy(a->data[i], &value, sizeof value);\n")
    | _ => ("", "", "    memcpy(&a->data[i], &value, sizeof value);\n")
  let readElement := match p.element with
    | .index => "    if (fscanf(cases, \"%zu\", &a->data[i]) != 1) return 6;\n"
    | .scalar k | .pointer k =>
      s!"    uint{k.width}_t bits;\n    {CCde.scalarName (.scalar k)} value;\n" ++
      "    _Static_assert(sizeof bits == sizeof value, \"scalar width\");\n" ++
      s!"    if (fscanf(cases, \"%\" SCNu{k.width}, &bits) != 1) return 6;\n" ++
      "    memcpy(&value, &bits, sizeof value);\n" ++ writeCell
  s!"{structName} \{ size_t n; {p.typeName} *data; {p.typeName} *saved;{storage} };\n" ++
  s!"static int lean_gen_read_{p.name}(FILE *cases, {structName} *a) \{\n" ++
  "  if (fscanf(cases, \"%zu\", &a->n) != 1) return 8;\n" ++
  "  if (a->n > 1000000 || a->n > SIZE_MAX / sizeof *a->data) return 4;\n" ++
  "  size_t bytes = (a->n ? a->n : 1) * sizeof *a->data;\n" ++
  "  a->data = malloc(bytes); a->saved = malloc(bytes);\n" ++
  "  if (!a->data || !a->saved) return 5;\n" ++ allocate ++
  "  for (size_t i = 0; i < a->n; ++i) {\n" ++ readElement ++ "  }\n" ++
  "  memcpy(a->saved, a->data, a->n * sizeof *a->data);\n  return 0;\n}\n"

private inductive Argument where
  | buffer (p : Parameter)
  | scalar (name : String) (kind : Cde.Scalar)
  | index (name : String)

private def Argument.signature : Argument → String
  | .buffer p => s!"size_t, {CCde.declaration p.element.ty "*" true}"
  | .scalar _ k => CCde.scalarName (.scalar k)
  | .index _ => "size_t"

private def Argument.actual : Argument → String
  | .buffer p => s!"{p.name}.n, {p.name}.n ? {p.name}.data : NULL"
  | .scalar name _ | .index name => name

private def Argument.local : Argument → String
  | .buffer p => s!"  struct input_{p.name} {p.name} = \{0};\n"
  | .scalar name k => s!"  {CCde.scalarName (.scalar k)} {name};\n  uint{k.width}_t {name}_bits;\n"
  | .index name => s!"  size_t {name};\n"

private def Argument.read : Argument → String
  | .buffer p => s!"  if ((err = lean_gen_read_{p.name}(cases, &{p.name})) != 0) goto cleanup;\n"
  | .scalar name k =>
    s!"  if (fscanf(cases, \"%\" SCNu{k.width}, &{name}_bits) != 1) \{ err = 6; goto cleanup; }\n" ++
    s!"  _Static_assert(sizeof {name} == sizeof {name}_bits, \"scalar width\");\n" ++
    s!"  memcpy(&{name}, &{name}_bits, sizeof {name});\n"
  | .index name => s!"  if (fscanf(cases, \"%zu\", &{name}) != 1) \{ err = 8; goto cleanup; }\n"

private structure Driver where
  table : String
  runner : String

/-- The kernel translation unit exports a typed dispatch table. The runner imports only that
table, so names from its I/O headers cannot collide with user procedures. -/
private def driverSource (result : Cde.Scalar) (args : List Argument) (names : Array String) : Driver :=
  -- The hosted entry returns C int. The typed dispatch table carries Int32.
  let mainAdapter := if names.contains "main" then
    "static int32_t lean_gen_main_result(void) { return (int32_t)main(); }\n" else ""
  let entries := names.toList.map (fun n => if n == "main" then "lean_gen_main_result" else n)
    |> String.intercalate ", "
  let signature := if args.isEmpty then "void" else args |>.map Argument.signature |> String.intercalate ", "
  let arguments := args |>.map Argument.actual |> String.intercalate ", "
  let buffers := args.filterMap fun | .buffer p => some p | _ => none
  let check := buffers |>.map (fun ⟨p, _⟩ =>
    s!"  if (memcmp({p}.data, {p}.saved, {p}.n * sizeof *{p}.data)) err = 7;\n") |> String.join
  let release := buffers |>.map (fun p =>
    let cells := if p.element matches .pointer _ then s!" free({p.name}.cells);" else ""
    s!"  free({p.name}.data); free({p.name}.saved);{cells}\n") |> String.join
  let t := CCde.scalarName (.scalar result)
  let table := s!"{t} (*const lean_gen_kernels[{names.size}])({signature})"
  let runner :=
    "\n#include <inttypes.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n" ++
    s!"extern {table};\n" ++
    (buffers |>.map Parameter.reader |> String.join) ++
    "static int lean_gen_run_case(FILE *cases, size_t which) {\n" ++
    (if args.isEmpty then "  (void)cases;\n" else "") ++ (args |>.map Argument.local |> String.join) ++
    s!"  int err = 0;\n  {t} result;\n  uint{result.width}_t bits;\n" ++
    (args |>.map Argument.read |> String.join) ++
    s!"  result = lean_gen_kernels[which]({arguments});\n" ++ check ++
    "  _Static_assert(sizeof result == sizeof bits, \"result width\");\n" ++
    "  memcpy(&bits, &result, sizeof bits);\n" ++
    s!"  if (!err) printf(\"%\" PRIu{result.width} \"\\n\", bits);\n" ++
    (if args.isEmpty then "" else "cleanup:\n") ++ release ++ "  return err;\n}\n" ++
    "int main(int argc, char **argv) {\n" ++
    "  if (argc != 2) return 2;\n  FILE *cases = fopen(argv[1], \"r\");\n  if (!cases) return 3;\n" ++
    "  size_t which;\n  int scanned, err;\n" ++
    "  while ((scanned = fscanf(cases, \"%zu\", &which)) == 1) {\n" ++
    "    if (which >= sizeof lean_gen_kernels / sizeof lean_gen_kernels[0]) return 4;\n" ++
    "    if ((err = lean_gen_run_case(cases, which)) != 0) return err;\n  }\n" ++
    "  fclose(cases);\n  return scanned == EOF ? 0 : 8;\n}\n"
  ⟨mainAdapter ++ table ++ " = {" ++ entries ++ "};\n", runner⟩

private def mainSource (result : Cde.Scalar) (params : List Parameter) (indexCount : Nat) :
    Array String → Driver :=
  let indices := List.range indexCount |>.map fun i => Argument.index s!"arg{i}"
  driverSource result (params.map .buffer ++ indices)

structure CompilerMode where
  name : String
  flags : Array String

def compilerModes : Array CompilerMode := #[
  { name := "O0", flags := #["-O0"] },
  { name := "O2", flags := #["-O2"] },
  { name := "sanitized", flags := #["-O1", "-g", "-fsanitize=address,undefined",
      "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"] }]

/-- Compiled C, with a typed batch invocation. All execution is managed by Lean
IO. Each call uses a file to avoid pipe backpressure for large random batches. -/
structure Compiled (Args : Type := U32ArrayArgs) (Result : Type := UInt32) where
  executable : System.FilePath
  invokeMany : Array Args → IO (Array Result)

/-- Exclusive creation decides ownership even when tasks or processes pick the same name. -/
private def reserveUnique {α : Type} (create : Nat → IO α) : IO α := do
  let mut id ← IO.monoNanosNow
  repeat
    try return ← create id
    catch
      | .alreadyExists .. => id := id + 1
      | err => throw err

private def invoke {Args : Type} (result : Cde.Scalar) (encodeRequest : Array Args → String)
    (directory executable : System.FilePath) (mode : CompilerMode)
    (args : Array Args) : IO (Array result.denote) := do
  let request ← reserveUnique fun id => do
    let path := directory / s!"call-{id}.txt"
    IO.FS.withFile path .writeNew fun handle => do
      args |> encodeRequest |> handle.putStr
      handle.flush
    return path
  let results ← try
    let output ← IO.Process.output { cmd := executable.toString, args := #[request.toString] }
    unless output.exitCode == 0 do
      throw (IO.userError s!"C execution failed ({mode.name}, exit {output.exitCode})\n{output.stderr}")
    let results ← decode result output.stdout
    unless results.size == args.size do
      throw (IO.userError s!"C returned {results.size} results for {args.size} inputs")
    pure results
  catch err =>
    throw (IO.userError s!"{err}\nExecutable: {executable}\nRequest: {request}")
  IO.FS.removeFile request
  return results

/-- Every handle owns a distinct source and executable under `directory`.
Failed invocations retain the exact request beside that executable for replay. -/
private def compileSource {Args : Type} (result : Cde.Scalar) (directory : System.FilePath) (mode : CompilerMode)
    (definitions : Array (String × String)) (driver : Array String → Driver)
    (encodeRequest : Array Args → String) : IO (Compiled Args result.denote) := do
  if definitions.isEmpty then throw (IO.userError "Cannot compile an empty kernel set")
  for (name, _) in definitions do
    IO.ofExcept (C11.validateProcedureName name)
  IO.FS.createDirAll directory
  let root ← IO.FS.realPath directory
  let runDir ← reserveUnique fun id => do
    let path := root / s!"run-{id}"
    IO.FS.createDir path
    return path
  let source := runDir / "kernels.c"
  let runner := runDir / "runner.c"
  let executable := runDir / "kernels"
  let functions := definitions |>.toList |>.map Prod.snd |> String.intercalate "\n"
  let harness := driver (definitions |>.map Prod.fst)
  -- The runner owns the process entry point. Rename kernel references to main in the test build.
  let testMain := "#ifdef LEAN_GEN_TEST_LINKAGE\n#define main lean_gen_object_main\nextern int main(void);\n#endif\n"
  IO.FS.writeFile source (CCde.preamble ++ testMain ++ functions ++ "\n" ++ harness.table)
  IO.FS.writeFile runner (CCde.preamble ++ harness.runner)
  let compiler := (← IO.getEnv "CC") |>.getD "cc"
  let output ← IO.Process.output {
    cmd := compiler
    args := #["-std=c11", "-Wall", "-Wextra", "-Werror", "-pedantic"] ++
      mode.flags ++ #["-DLEAN_GEN_TEST_LINKAGE", source.toString, runner.toString, "-o", executable.toString] }
  unless output.exitCode == 0 do
    throw (IO.userError s!"C compilation failed ({mode.name}) for {source}\n{output.stderr}")
  return { executable, invokeMany := invoke result encodeRequest runDir executable mode }

def compile (directory : System.FilePath) (mode : CompilerMode)
    (kernels : Array (String × CCde.backend.Stm Unit .u32)) : IO Compiled :=
  let definitions := kernels |>.map fun (name, body) => (name, CCde.render name body)
  compileSource .u32 directory mode definitions (mainSource .u32 [parameter "input" .u32] 0) encode

def compilePairs (directory : System.FilePath) (mode : CompilerMode)
    (element : Element)
    (kernels : Array (String × Cde.PairKernel (.scalar element.scalar))) :
    IO (Compiled (PairArgs element.scalar.denote)) :=
  let definitions := kernels |>.map fun (name, body) => (name, CCde.renderPair name body)
  compileSource .u32 directory mode definitions
    (mainSource .u32 [parameter "left" element.scalar, parameter "right" element.scalar] 0)
    (encodeArrays element.scalar element.scalar)

/-- Compile kernels sharing an array input type and a scalar result type. -/
def compileArray (directory : System.FilePath) (mode : CompilerMode)
    (input result : Cde.Scalar)
    (kernels : Array (String × (CCde.ArrayArg 0 (.scalar input) →
      CCde.backend.Stm Unit (.scalar result)))) :
    IO (Compiled (ArrayArgs input.denote) result.denote) :=
  let definitions := kernels |>.map fun (name, body) => (name, CCde.renderArray input result name body)
  compileSource result directory mode definitions (mainSource result [parameter "input" input] 0)
    (encodeTyped input)

def compileIndexedArray (directory : System.FilePath) (mode : CompilerMode)
    (input result : Cde.Scalar) (count : Nat)
    (kernels : Array (String × (CCde.ArrayArg 0 (.scalar input) →
      Vector (CCde.backend.Exp Unit .index) count → CCde.backend.Stm Unit (.scalar result)))) :
    IO (Compiled (IndexedArgs input.denote count) result.denote) := do
  let definitions := kernels |>.map fun (name, body) => (name, CCde.renderIndexedArray input result name body)
  compileSource result directory mode definitions (mainSource result [parameter "input" input] count)
    (encodeIndexed input)

/-- Compile a shaped matrix kernel behind its checked flat-buffer entry point. -/
def compileMatrix (directory : System.FilePath) (mode : CompilerMode)
    (element result : Cde.Scalar) (shape : CCde.MatrixShape)
    (kernels : Array (String × CCde.MatrixKernel CCde.backend shape element result)) :
    IO (Compiled (IndexedArgs element.denote shape.indexCount) result.denote) := do
  let definitions := kernels.map fun (name, body) => (name, CCde.renderMatrix element result shape name body)
  compileSource result directory mode definitions (mainSource result [parameter "input" element] shape.indexCount)
    (encodeIndexed element)

/-- Compile kernels with two independently typed array parameters. -/
def compileArrays (directory : System.FilePath) (mode : CompilerMode)
    (l r result : Cde.Scalar)
    (kernels : Array (String × (CCde.ArrayArg 0 (.scalar l) → CCde.ArrayArg 1 (.scalar r) →
      CCde.backend.Stm Unit (.scalar result)))) :
    IO (Compiled (PairArgs l.denote r.denote) result.denote) :=
  let definitions := kernels |>.map fun (name, body) => (name, CCde.renderArrays l r result name body)
  compileSource result directory mode definitions (mainSource result [parameter "left" l, parameter "right" r] 0)
    (encodeArrays l r)

/-- Run emitted entry points taking two flat buffers (capacity, data) followed
by size_t operands. The operands may include logical lengths of rectangular views. -/
def compileIndexedPairSources (directory : System.FilePath) (mode : CompilerMode)
    (l r : InputElement) (result : Cde.Scalar) (count : Nat) (definitions : Array (String × String)) :
    IO (Compiled (IndexedPairArgs l.native r.native count) result.denote) :=
  compileSource result directory mode definitions
    (mainSource result [⟨"left", l⟩, ⟨"right", r⟩] count) (encodeIndexedPairs l r)

def compileIndexedArrays (directory : System.FilePath) (mode : CompilerMode)
    (l r : InputElement) (result : Cde.Scalar) (count : Nat)
    (kernels : Array (String × (CCde.ArrayArg 0 l.ty → CCde.ArrayArg 1 r.ty →
      Vector (CCde.backend.Exp Unit .index) count → CCde.backend.Stm Unit (.scalar result)))) :
    IO (Compiled (IndexedPairArgs l.native r.native count) result.denote) := do
  let definitions := kernels |>.map fun (name, body) => (name, CCde.renderIndexedArrays name body)
  compileIndexedPairSources directory mode l r result count definitions

/-- The native input for one selected entry: a value for one argument, a tuple for several. -/
abbrev ProcArgs : List CdeTop.Param → Type
  | [] => Unit
  | [p] => p.Input
  | p :: q :: ps => p.Input × ProcArgs (q :: ps)

private def encodeParam : (p : CdeTop.Param) → p.Input → String
  | .base k, x => " " ++ toString (k.toBits x)
  | .array k, xs => encodeArray (toString ∘ k.toBits) xs

private def encodeFields : (ps : List CdeTop.Param) → ProcArgs ps → String
  | [], () => ""
  | [p], x => encodeParam p x
  | p :: q :: ps, (x, xs) => encodeParam p x ++ encodeFields (q :: ps) xs

/-- Replay input uses the same parameter order and scalar bit patterns as the C marshaller. -/
def encodeProc (ps : List CdeTop.Param) (cases : Array (ProcArgs ps)) : String :=
  cases |>.toList |>.map (fun xs => "0" ++ encodeFields ps xs ++ "\n") |> String.join

/-- Compile all definitions and invoke the entry returned by the module builder. -/
def compileModule {ps : List CdeTop.Param} {r : Cde.Scalar} (directory : System.FilePath)
    (mode : CompilerMode) (program : CCde.top.Module (CdeTop.Ref CCde.top ps r)) :
    IO (Compiled (ProcArgs ps) r.denote) := do
  let entry ← IO.ofExcept (CCde.moduleEntry program)
  let args := ps.zipIdx.map fun (p, i) => match p with
    | .base k => Argument.scalar s!"arg{i}" k
    | .array k => Argument.buffer (parameter s!"arg{i}" k)
  compileSource r directory mode #[entry] (driverSource r args) (encodeProc ps)

/-- Compile a standalone procedure as a single-entry module. -/
def compileProc {ps : List CdeTop.Param} {r : Cde.Scalar} (directory : System.FilePath)
    (mode : CompilerMode) (name : String) (p : CCde.top.Proc ps r) :
    IO (Compiled (ProcArgs ps) r.denote) :=
  compileModule directory mode (CCde.top.define name p)

end LeanGen.Testing.CCall
