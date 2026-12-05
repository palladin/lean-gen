import LeanGen.CCde

/-! A typed process-based C invocation adapter, generated and controlled by Lean.
The current ABI is `(size_t, const uint32_t *) → uint32_t`. This module contains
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

/-- Text is a transport encoding; the generated adapter materializes a contiguous
UInt32 array and calls the kernel with its length and pointer. -/
def encode (args : Array U32ArrayArgs) : String :=
  args
    |>.toList
    |>.map (fun arg =>
      let payload := arg.values
        |>.toList
        |>.map (fun x => s!" {x.toNat}")
        |> String.join
      s!"{arg.kernel} {arg.values.size}{payload}\n")
    |> String.join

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

/-- C-side marshalling for this calling signature, emitted by Lean. The list of
entry names is generated alongside the kernels and is not supplied as test data. -/
private def mainSource (names : Array String) : String :=
  let entries := names |>.toList |> String.intercalate ","
  "\n#include <inttypes.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n" ++
  "typedef uint32_t (*kernel_fn)(size_t, const uint32_t *);\n" ++
  "static const kernel_fn kernels[] = {" ++ entries ++ "};\n" ++
  "int main(int argc, char **argv) {\n" ++
  "  if (argc != 2) return 2;\n" ++
  "  FILE *cases = fopen(argv[1], \"r\");\n" ++
  "  if (!cases) return 3;\n" ++
  "  size_t which, n;\n" ++
  "  int scanned;\n" ++
  "  while ((scanned = fscanf(cases, \"%zu %zu\", &which, &n)) == 2) {\n" ++
  "    if (which >= sizeof kernels / sizeof kernels[0] || n > 1000000) return 4;\n" ++
  "    const size_t capacity = n ? n : 1;\n" ++
  "    uint32_t *input = malloc(capacity * sizeof *input);\n" ++
  "    uint32_t *saved = malloc(capacity * sizeof *saved);\n" ++
  "    if (!input || !saved) return 5;\n" ++
  "    for (size_t i = 0; i < n; ++i)\n" ++
  "      if (fscanf(cases, \"%\" SCNu32, &input[i]) != 1) return 6;\n" ++
  "    memcpy(saved, input, n * sizeof *input);\n" ++
  "    uint32_t result = kernels[which](n, n ? input : NULL);\n" ++
  "    if (memcmp(input, saved, n * sizeof *input) != 0) return 7;\n" ++
  "    printf(\"%\" PRIu32 \"\\n\", result);\n" ++
  "    free(input);\n" ++
  "    free(saved);\n" ++
  "  }\n" ++
  "  fclose(cases);\n" ++
  "  return scanned == EOF ? 0 : 8;\n" ++
  "}\n"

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
structure Compiled where
  executable : System.FilePath
  invokeMany : Array U32ArrayArgs → IO (Array UInt32)

/-- Exclusive creation decides ownership even when tasks or processes pick the same name. -/
private def reserveUnique {α : Type} (create : Nat → IO α) : IO α := do
  let mut id ← IO.monoNanosNow
  repeat
    try return ← create id
    catch
      | .alreadyExists .. => id := id + 1
      | err => throw err

private def invoke (directory executable : System.FilePath) (mode : CompilerMode)
    (args : Array U32ArrayArgs) : IO (Array UInt32) := do
  let request ← reserveUnique fun id => do
    let path := directory / s!"call-{id}.txt"
    IO.FS.withFile path .writeNew fun handle => do
      args |> encode |> handle.putStr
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
def compile (directory : System.FilePath) (mode : CompilerMode)
    (kernels : Array (String × CCde.backend.Stm Unit UInt32)) : IO Compiled := do
  if kernels.isEmpty then throw (IO.userError "Cannot compile an empty kernel set")
  IO.FS.createDirAll directory
  let root ← IO.FS.realPath directory
  let runDir ← reserveUnique fun id => do
    let path := root / s!"run-{id}"
    IO.FS.createDir path
    return path
  let source := runDir / "kernels.c"
  let executable := runDir / "kernels"
  let definitions := kernels
    |>.toList
    |>.map (fun (name, body) => CCde.render name body ++ "\n")
    |> String.join
  let driver := kernels |>.map Prod.fst |> mainSource
  IO.FS.writeFile source (CCde.preamble ++ definitions ++ driver)
  let compiler := (← IO.getEnv "CC") |>.getD "cc"
  let output ← IO.Process.output {
    cmd := compiler
    args := #["-std=c11", "-Wall", "-Wextra", "-Werror", "-pedantic"] ++
      mode.flags ++ #[source.toString, "-o", executable.toString] }
  unless output.exitCode == 0 do
    throw (IO.userError s!"C compilation failed ({mode.name}) for {source}\n{output.stderr}")
  return { executable, invokeMany := invoke runDir executable mode }

end LeanGen.Testing.CCall
