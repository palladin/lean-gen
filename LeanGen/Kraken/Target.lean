import LeanGen.AArch64Cde
import LeanGen.X64Cde

/-! Native assembly selection for checked Kraken programs. Both paths use the
same procedure table and the host's object format. -/

set_option autoImplicit false

namespace LeanGen

inductive NativeTarget where
  | aarch64 | x86_64
  deriving BEq, Repr

namespace NativeTarget

instance : ToString NativeTarget where
  toString
    | .aarch64 => "AArch64"
    | .x86_64 => "x86-64"

def parse : String → Except String NativeTarget
  | "arm64" | "aarch64" => pure .aarch64
  | "x86_64" | "x86-64" => pure .x86_64
  | s => throw s!"Unsupported architecture '{s}'"

/-- Follow the Lean toolchain ABI, including when Lean runs under translation. -/
def host : Except String NativeTarget := do
  unless System.Platform.isLinux || System.Platform.isOSX do
    throw s!"Unsupported native platform '{System.Platform.target}'"
  parse ((System.Platform.target.splitOn "-").headD "")

/-- Choose the final interpretation before the kernel is instantiated. -/
abbrev compiler : NativeTarget → Native.Generator
  | .aarch64 => AArch64.generator
  | .x86_64 => X64.generator

end NativeTarget

private def x64Worker (request : X64.Request) : IO String := do
  let adjacent := (← IO.appDir) / "lean-gen-x64"
  let localBuild := (← IO.currentDir) / ".lake" / "build" / "bin" / "lean-gen-x64"
  let exe := if ← adjacent.pathExists then adjacent else localBuild
  unless ← exe.pathExists do
    throw <| IO.userError "Missing the Kraken x86-64 emitter. Run `lake build lean-gen-x64`."
  let output ← IO.Process.output { cmd := exe.toString } (some (Lean.toJson request).compress)
  unless output.exitCode == 0 do
    throw <| IO.userError s!"Kraken x86-64 worker failed ({output.exitCode})\n{output.stderr}"
  return output.stdout

/-- Run the selected code in Kraken's x86-64 model with a concrete word ABI. -/
def X64.execute (fs : X64.Module) (input : X64.Call) : IO X64.Outcome := do
  IO.ofExcept fs.check
  let entries := fs.toList.map fun f => (f.name, f.signature.args.size)
  unless entries.lookup input.entry == some input.args.size do
    throw <| IO.userError s!"Unknown procedure or incorrect arity for '{input.entry}'"
  let result ← x64Worker (.execute fs.plan input)
  IO.ofExcept (Lean.Json.parse result >>= Lean.fromJson?)

/-- Local labels stay unchanged. Only calls and exported entry points need
the platform-specific external symbol prefix. -/
def X64.assembly (exports : List String) (code : List X64.Step) : IO String := do
  let plan := code.toArray.map fun d => match d with
    | .label s => if exports.contains s then .label (Native.symbol s) else d
    | .call s n => .call (Native.symbol s) n
    | _ => d
  return Native.assemblyFile exports (← x64Worker (.render plan))

namespace NativeTarget

/-- The module's instruction type must match the chosen architecture. -/
def render : (target : NativeTarget) → Native.Module target.compiler.D → IO String
  | .aarch64, fs => IO.ofExcept (AArch64.Module.render fs)
  | .x86_64, fs => do
    IO.ofExcept (X64.Module.check fs)
    X64.assembly (fs.toList.map (·.name)) (Native.Module.directives fs)

def writeAssembly (target : NativeTarget) (fs : Native.Module target.compiler.D)
    (path : System.FilePath) : IO Unit := do
  IO.FS.writeFile path (← target.render fs)

def ppModule (target : NativeTarget) {α : Type} (m : target.compiler.top.Module α)
    [CdeTop.CheckExport target.compiler.top α] : IO String := do
  target.render (← IO.ofExcept (target.compiler.compileModule m))

def ppProc (target : NativeTarget) {ps : List CdeTop.Param} {r : Cde.Scalar} {w : Option Cde.Scalar}
    (name : String) (p : target.compiler.top.Proc ps r w) : IO String :=
  match w with
  | none => target.ppModule (target.compiler.top.define name p)
  | some _ => do target.render #[← IO.ofExcept (target.compiler.compileProc name p)]

end NativeTarget
end LeanGen
