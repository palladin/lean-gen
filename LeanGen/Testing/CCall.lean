import LeanGen.CCde

/-! A typed process-based C invocation adapter, generated and controlled by Lean.
Each read-only array is passed as a length and pointer. This module contains
transport and compilation only; it contains no kernel algorithm or test oracle.
-/

set_option autoImplicit false

namespace LeanGen.Testing.CCall

/-- Low-level array arguments. The length is derived from the array, so it cannot
disagree with the payload during marshalling. `kernel` selects a compiled entry. -/
structure U32ArrayArgs where
  kernel : Nat
  values : Array UInt32
  deriving Repr

def U32ArrayArgs.ofList (kernel : Nat) (values : List UInt32) : U32ArrayArgs :=
  { kernel, values := values |>.toArray }

@[simp] theorem U32ArrayArgs.ofList_values_toList (kernel : Nat) (values : List UInt32) :
    (values |> ofList kernel |>.values |>.toList) = values := by simp [ofList]

structure PairArgs (α : Type) where
  kernel : Nat
  left : Array α
  right : Array α
  deriving Repr

def PairArgs.ofLists {α : Type} (kernel : Nat) (input : List α × List α) : PairArgs α :=
  ⟨kernel, input.1.toArray, input.2.toArray⟩

private def encodeArray {α : Type} [ToString α] (xs : Array α) : String :=
  let values := xs |>.toList |>.map (fun x => s!" {x}") |> String.join
  s!" {xs.size}{values}"

/-- Each selector is followed by a length and its payload for each array. -/
def encode (args : Array U32ArrayArgs) : String :=
  args |>.toList |>.map (fun arg => s!"{arg.kernel}{encodeArray arg.values}\n") |> String.join

def encodePairs {α : Type} [ToString α] (args : Array (PairArgs α)) : String :=
  args |>.toList |>.map (fun arg => s!"{arg.kernel}{encodeArray arg.left}{encodeArray arg.right}\n")
    |> String.join

/-- Scalar element types supported by the test transport. -/
inductive Element : Type → Type
  | word : Element UInt32
  | byte : Element UInt8

def Element.base {α : Type} : Element α → Cde.TBase α
  | .word => .word
  | .byte => .byte

private def decode (text : String) : IO (Array UInt32) := do
  let mut result := #[]
  for line in text |>.splitOn "\n" do
    if line.isEmpty then continue
    let some value := line.toNat?
      | throw (IO.userError s!"Invalid C UInt32 result: {line}")
    unless value < UInt32.size do
      throw (IO.userError s!"C result is outside UInt32: {line}")
    result := result.push (UInt32.ofNat value)
  return result

/-- Generate the marshaller from the array parameters of the compiled signature. -/
private def mainSource {α : Type} (element : Element α) (params : List String)
    (names : Array String) : String :=
  let entries := names.toList |> String.intercalate ", "
  let signature := params |>.map (fun _ => "size_t, const element_t *") |> String.intercalate ", "
  let arguments := params |>.map (fun p => s!"{p}.n, {p}.n ? {p}.data : NULL") |> String.intercalate ", "
  let locals := params |>.map (fun p => "  struct input_array " ++ p ++ " = {0};\n") |> String.join
  let read := params |>.map (fun p =>
    s!"  if ((err = read_array(cases, &{p})) != 0) goto cleanup;\n") |> String.join
  let check := params |>.map (fun p =>
    s!"  if (memcmp({p}.data, {p}.saved, {p}.n * sizeof(element_t))) err = 7;\n") |> String.join
  let release := params |>.map (fun p => s!"  free({p}.data); free({p}.saved);\n") |> String.join
  let format := match element with | .word => "SCNu32" | .byte => "SCNu8"
  "\n#include <inttypes.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n" ++
  s!"typedef {CCde.scalarName element.base} element_t;\n" ++
  s!"typedef uint32_t (*kernel_fn)({signature});\n" ++
  "static const kernel_fn kernels[] = {" ++ entries ++ "};\n" ++
  "struct input_array { size_t n; element_t *data, *saved; };\n" ++
  "static int read_array(FILE *cases, struct input_array *a) {\n" ++
  "  if (fscanf(cases, \"%zu\", &a->n) != 1) return 8;\n" ++
  "  if (a->n > 1000000 || a->n > SIZE_MAX / sizeof(element_t)) return 4;\n" ++
  "  size_t bytes = (a->n ? a->n : 1) * sizeof(element_t);\n" ++
  "  a->data = malloc(bytes); a->saved = malloc(bytes);\n" ++
  "  if (!a->data || !a->saved) return 5;\n" ++
  "  for (size_t i = 0; i < a->n; ++i)\n" ++
  s!"    if (fscanf(cases, \"%\" {format}, &a->data[i]) != 1) return 6;\n" ++
  "  memcpy(a->saved, a->data, a->n * sizeof(element_t));\n  return 0;\n}\n" ++
  "static int run_case(FILE *cases, size_t which) {\n" ++ locals ++
  "  int err = 0;\n  uint32_t result;\n" ++ read ++
  s!"  result = kernels[which]({arguments});\n" ++ check ++
  "  if (!err) printf(\"%\" PRIu32 \"\\n\", result);\ncleanup:\n" ++ release ++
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
structure Compiled (Args : Type := U32ArrayArgs) where
  executable : System.FilePath
  invokeMany : Array Args → IO (Array UInt32)

/-- Exclusive creation decides ownership even when tasks or processes pick the same name. -/
private def reserveUnique {α : Type} (create : Nat → IO α) : IO α := do
  let mut id ← IO.monoNanosNow
  repeat
    try return ← create id
    catch
      | .alreadyExists .. => id := id + 1
      | err => throw err

private def invoke {Args : Type} (encodeRequest : Array Args → String)
    (directory executable : System.FilePath) (mode : CompilerMode)
    (args : Array Args) : IO (Array UInt32) := do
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
    let results ← decode output.stdout
    unless results.size == args.size do
      throw (IO.userError s!"C returned {results.size} results for {args.size} inputs")
    pure results
  catch err =>
    throw (IO.userError s!"{err}\nExecutable: {executable}\nRequest: {request}")
  IO.FS.removeFile request
  return results

/-- Every handle owns a distinct source and executable under `directory`.
Failed invocations retain the exact request beside that executable for replay. -/
private def compileSource {Args : Type} (directory : System.FilePath) (mode : CompilerMode)
    (definitions : Array (String × String)) (driver : Array String → String)
    (encodeRequest : Array Args → String) : IO (Compiled Args) := do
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
  return { executable, invokeMany := invoke encodeRequest runDir executable mode }

def compile (directory : System.FilePath) (mode : CompilerMode)
    (kernels : Array (String × CCde.backend.Stm Unit UInt32)) : IO Compiled :=
  let definitions := kernels |>.map fun (name, body) => (name, CCde.render name body)
  compileSource directory mode definitions (mainSource .word ["input"]) encode

def compilePairs {α : Type} [ToString α] (directory : System.FilePath) (mode : CompilerMode)
    (element : Element α)
    (kernels : Array (String × Cde.PairKernel α)) :
    IO (Compiled (PairArgs α)) :=
  let definitions := kernels |>.map fun (name, body) => (name, CCde.renderPair element.base name body)
  compileSource directory mode definitions (mainSource element ["left", "right"]) encodePairs

end LeanGen.Testing.CCall
