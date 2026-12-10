import Lake
open Lake DSL System

package «lean-gen» where
  version := v!"0.1.0"
  testDriver := "leanGenTest"

require plausible from git "https://github.com/leanprover-community/plausible"
  @ "054b228ce0ac61d767c6e71ba73a24728f191b72"

input_file materializerSource where
  path := "native/materialize.cpp"
  text := true

/-- Build the primitive adapter against the same LLVM major as the emission toolchain. -/
target llvmTool pkg : FilePath := do
  let src ← materializerSource.fetch
  let out := pkg.binDir / "lean-gen-llvm"
  buildFileAfterDep out src fun file => do
    let configured ← IO.getEnv "LLVM_CONFIG"
    let candidates := if let some cfg := configured then [cfg] else
      ["llvm-config-19", "llvm-config", "/opt/homebrew/opt/llvm@19/bin/llvm-config",
       "/usr/local/opt/llvm@19/bin/llvm-config"]
    for cfg in candidates do
      let version ← try IO.Process.output {cmd := cfg, args := #["--version"]} catch _ => continue
      if version.exitCode != 0 || !version.stdout.startsWith "19." then continue
      let get (arg : String) : IO String := do
        return (← IO.Process.run {cmd := cfg, args := #[arg]}).trimAscii.toString
      let libs ← IO.Process.run {cmd := cfg, args := #["--link-shared", "--libfiles"]}
      let cc := (← IO.getEnv "CXX").getD "c++"
      let tmp := out.addExtension s!"tmp-{← IO.monoNanosNow}"
      try
        proc {cmd := cc, args := #["-std=c++17", "-I", ← get "--includedir", file.toString,
          libs.trimAscii.toString, "-o", tmp.toString]}
        IO.FS.rename tmp out
      finally
        if ← tmp.pathExists then IO.FS.removeFile tmp
      return
    error "Install the LLVM 19 development package or set LLVM_CONFIG to its llvm-config executable"

@[default_target] lean_lib LeanGen where
  needs := #[llvmTool]

@[default_target] lean_lib LeanGenTests

@[default_target] lean_exe «lean-gen-demo» where
  root := `Main

@[default_target] lean_exe leanGenTest where
  root := `LeanGenTests.Main
