import Lean.Util.Path

/-! Lake builds the host project with the release toolchain. Use a matching LLVM-enabled
Lean for emission, keeping the project modules on the child's search path. -/

set_option autoImplicit false
namespace LeanGen.LLVM

def runLLVM (mod : Lean.Name) (args : List String) : IO Unit := do
  let name := (← IO.getEnv "LEAN_GEN_LLVM_TOOLCHAIN").getD s!"lean-{Lean.versionStringCore}-llvm19"
  if (← IO.getEnv "LEAN_GEN_LLVM_CHILD").isSome then
    throw (IO.userError s!"Toolchain {name} has no LLVM backend")
  let source ← Lean.findLean (← Lean.getSrcSearchPath) mod
  let mut env := #[("LEAN_SYSROOT", none), ("LEAN_GEN_LLVM_CHILD", some "1")]
  if let some root ← IO.getEnv "LEAN_SYSROOT" then
    for key in ["DYLD_LIBRARY_PATH", "LD_LIBRARY_PATH"] do
      if let some value ← IO.getEnv key then
        let paths := (System.SearchPath.parse value).filter fun p =>
          p != System.FilePath.mk root / "lib" && p != System.FilePath.mk root / "lib" / "lean"
        env := env.push (key, some (System.SearchPath.toString paths))
  let child ← IO.Process.spawn {
    cmd := "elan"
    args := #["run", name, "lean", "--run", source.toString] ++ args.toArray
    env }
  let rc ← child.wait
  if rc != 0 then throw (IO.userError s!"LLVM worker exited with status {rc}")

/-- Run many emissions in one worker when the caller uses stock Lean. -/
def withLLVM (mod : Lean.Name) (args : List String) (run : IO Unit) : IO Unit := do
  if Lean.Internal.hasLLVMBackend () then run else runLLVM mod args

end LeanGen.LLVM
