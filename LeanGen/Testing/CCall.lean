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
def encodeTyped {α : Type} (k : Cde.Scalar α) (args : Array (ArrayArgs α)) : String :=
  args |>.toList |>.map (fun a => s!"{a.kernel}{encodeArray (toString ∘ k.toBits) a.values}\n")
    |> String.join

def encodeArrays {α β : Type} (l : Cde.Scalar α) (r : Cde.Scalar β)
    (args : Array (PairArgs α β)) : String :=
  args |>.toList |>.map (fun a =>
    s!"{a.kernel}{encodeArray (toString ∘ l.toBits) a.left}{encodeArray (toString ∘ r.toBits) a.right}\n")
    |> String.join

abbrev encode := encodeTyped .u32

/-- Decimal replay format of the original byte/word pair entry points. -/
def encodePairs {α : Type} [ToString α] (args : Array (PairArgs α)) : String :=
  args |>.toList |>.map (fun a =>
    s!"{a.kernel}{encodeArray toString a.left}{encodeArray toString a.right}\n") |> String.join

/-- Element choices of the original homogeneous, word-returning pair API. -/
inductive Element : Type → Type
  | word : Element UInt32
  | byte : Element UInt8

def Element.scalar {α : Type} : Element α → Cde.Scalar α
  | .word => .u32
  | .byte => .u8

def Element.base {α : Type} (k : Element α) := Cde.TBase.scalar k.scalar

private def decode {α : Type} (k : Cde.Scalar α) (text : String) : IO (Array α) := do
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
  typeName : String
  width : Nat

private def parameter {α : Type} (name : String) (k : Cde.Scalar α) : Parameter :=
  ⟨name, CCde.scalarName (.scalar k), k.width⟩

private def Parameter.reader (p : Parameter) : String :=
  let structName := s!"struct input_{p.name}"
  s!"{structName} \{ size_t n; {p.typeName} *data, *saved; };\n" ++
  s!"static int read_{p.name}(FILE *cases, {structName} *a) \{\n" ++
  "  if (fscanf(cases, \"%zu\", &a->n) != 1) return 8;\n" ++
  "  if (a->n > 1000000 || a->n > SIZE_MAX / sizeof *a->data) return 4;\n" ++
  "  size_t bytes = (a->n ? a->n : 1) * sizeof *a->data;\n" ++
  "  a->data = malloc(bytes); a->saved = malloc(bytes);\n" ++
  "  if (!a->data || !a->saved) return 5;\n" ++
  "  for (size_t i = 0; i < a->n; ++i) {\n" ++
  s!"    uint{p.width}_t bits;\n    {p.typeName} value;\n" ++
  "    _Static_assert(sizeof bits == sizeof value, \"scalar width\");\n" ++
  s!"    if (fscanf(cases, \"%\" SCNu{p.width}, &bits) != 1) return 6;\n" ++
  "    memcpy(&value, &bits, sizeof value);\n    memcpy(&a->data[i], &value, sizeof value);\n  }\n" ++
  "  memcpy(a->saved, a->data, a->n * sizeof *a->data);\n  return 0;\n}\n"

/-- Generate the marshaller from the same scalar witnesses as the kernel signature. -/
private def mainSource {α : Type} (result : Cde.Scalar α) (params : List Parameter)
    (names : Array String) : String :=
  let entries := names.toList |> String.intercalate ", "
  let signature := params |>.map (fun p => s!"size_t, const {p.typeName} *") |> String.intercalate ", "
  let arguments := params |>.map (fun ⟨p, _, _⟩ => s!"{p}.n, {p}.n ? {p}.data : NULL")
    |> String.intercalate ", "
  let locals := params |>.map (fun ⟨p, _, _⟩ => s!"  struct input_{p} {p} = \{0};\n") |> String.join
  let read := params |>.map (fun ⟨p, _, _⟩ =>
    s!"  if ((err = read_{p}(cases, &{p})) != 0) goto cleanup;\n") |> String.join
  let check := params |>.map (fun ⟨p, _, _⟩ =>
    s!"  if (memcmp({p}.data, {p}.saved, {p}.n * sizeof *{p}.data)) err = 7;\n") |> String.join
  let release := params |>.map (fun p => s!"  free({p.name}.data); free({p.name}.saved);\n") |> String.join
  let t := CCde.scalarName (.scalar result)
  "\n#include <inttypes.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n" ++
  s!"typedef {t} (*kernel_fn)({signature});\n" ++
  "static const kernel_fn kernels[] = {" ++ entries ++ "};\n" ++
  (params |>.map Parameter.reader |> String.join) ++
  "static int run_case(FILE *cases, size_t which) {\n" ++ locals ++
  s!"  int err = 0;\n  {t} result;\n  uint{result.width}_t bits;\n" ++ read ++
  s!"  result = kernels[which]({arguments});\n" ++ check ++
  "  _Static_assert(sizeof result == sizeof bits, \"result width\");\n" ++
  "  memcpy(&bits, &result, sizeof bits);\n" ++
  s!"  if (!err) printf(\"%\" PRIu{result.width} \"\\n\", bits);\ncleanup:\n" ++ release ++
  "  return err;\n}\n" ++
  "int main(int argc, char **argv) {\n" ++
  "  if (argc != 2) return 2;\n  FILE *cases = fopen(argv[1], \"r\");\n  if (!cases) return 3;\n" ++
  "  size_t which;\n  int scanned, err;\n" ++
  "  while ((scanned = fscanf(cases, \"%zu\", &which)) == 1) {\n" ++
  "    if (which >= sizeof kernels / sizeof kernels[0]) return 4;\n" ++
  "    if ((err = run_case(cases, which)) != 0) return err;\n  }\n" ++
  "  fclose(cases);\n  return scanned == EOF ? 0 : 8;\n}\n"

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

private def invoke {Args Result : Type} (result : Cde.Scalar Result) (encodeRequest : Array Args → String)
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
private def compileSource {Args Result : Type} (result : Cde.Scalar Result) (directory : System.FilePath) (mode : CompilerMode)
    (definitions : Array (String × String)) (driver : Array String → String)
    (encodeRequest : Array Args → String) : IO (Compiled Args Result) := do
  if definitions.isEmpty then throw (IO.userError "Cannot compile an empty kernel set")
  IO.FS.createDirAll directory
  let root ← IO.FS.realPath directory
  let runDir ← reserveUnique fun id => do
    let path := root / s!"run-{id}"
    IO.FS.createDir path
    return path
  let source := runDir / "kernels.c"
  let executable := runDir / "kernels"
  let functions := definitions |>.toList |>.map Prod.snd |> String.intercalate "\n"
  IO.FS.writeFile source (CCde.preamble ++ functions ++ driver (definitions |>.map Prod.fst))
  let compiler := (← IO.getEnv "CC") |>.getD "cc"
  let output ← IO.Process.output {
    cmd := compiler
    args := #["-std=c11", "-Wall", "-Wextra", "-Werror", "-pedantic"] ++
      mode.flags ++ #[source.toString, "-o", executable.toString] }
  unless output.exitCode == 0 do
    throw (IO.userError s!"C compilation failed ({mode.name}) for {source}\n{output.stderr}")
  return { executable, invokeMany := invoke result encodeRequest runDir executable mode }

def compile (directory : System.FilePath) (mode : CompilerMode)
    (kernels : Array (String × CCde.backend.Stm Unit UInt32)) : IO Compiled :=
  let definitions := kernels |>.map fun (name, body) => (name, CCde.render name body)
  compileSource .u32 directory mode definitions (mainSource .u32 [parameter "input" .u32]) encode

def compilePairs {α : Type} [ToString α] (directory : System.FilePath) (mode : CompilerMode)
    (element : Element α)
    (kernels : Array (String × Cde.PairKernel α)) :
    IO (Compiled (PairArgs α)) :=
  let definitions := kernels |>.map fun (name, body) => (name, CCde.renderPair element.base name body)
  compileSource .u32 directory mode definitions
    (mainSource .u32 [parameter "left" element.scalar, parameter "right" element.scalar])
    (encodeArrays element.scalar element.scalar)

/-- Compile kernels sharing an array input type and a scalar result type. -/
def compileArray {α β : Type} (directory : System.FilePath) (mode : CompilerMode)
    (input : Cde.Scalar α) (result : Cde.Scalar β)
    (kernels : Array (String × (CCde.backend.Arr α → CCde.backend.Stm Unit β))) :
    IO (Compiled (ArrayArgs α) β) :=
  let definitions := kernels |>.map fun (name, body) => (name, CCde.renderArray input result name body)
  compileSource result directory mode definitions (mainSource result [parameter "input" input])
    (encodeTyped input)

/-- Compile kernels with two independently typed array parameters. -/
def compileArrays {α β γ : Type} (directory : System.FilePath) (mode : CompilerMode)
    (l : Cde.Scalar α) (r : Cde.Scalar β) (result : Cde.Scalar γ)
    (kernels : Array (String × (CCde.backend.Arr α → CCde.backend.Arr β → CCde.backend.Stm Unit γ))) :
    IO (Compiled (PairArgs α β) γ) :=
  let definitions := kernels |>.map fun (name, body) => (name, CCde.renderArrays l r result name body)
  compileSource result directory mode definitions (mainSource result [parameter "left" l, parameter "right" r])
    (encodeArrays l r)

end LeanGen.Testing.CCall
