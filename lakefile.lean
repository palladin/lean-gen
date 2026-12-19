import Lake
open Lake DSL

package «lean-gen» where
  version := v!"0.1.0"
  testDriver := "leanGenTest"

require plausible from git "https://github.com/leanprover-community/plausible"
  @ "054b228ce0ac61d767c6e71ba73a24728f191b72"

require «verified-c-compiler» from git "https://github.com/kim-em/lean-verified-c-compiler"
  @ "81c398b41a3aa6d9ef3991b43adb129c252bdd1e"

@[default_target] lean_lib LeanGen

@[default_target] lean_lib LeanGenTests

@[default_target] lean_exe «lean-gen-demo» where
  root := `LeanGen.Demo

def nativeHost := System.Platform.isLinux && System.Platform.target.startsWith "x86_64"

-- Generation works on any host. Linking the viewer requires the target ABI.
target mandelbrotKernel pkg : System.FilePath := do
  unless nativeHost do
    error "The verified C backend currently links native code on x86-64 Linux."
  let some demo := pkg.findLeanExe? `«lean-gen-demo» | error "Missing lean-gen-demo"
  let dir := pkg.irDir / "mandelbrot"
  let asm ← buildFileAfterDep (dir / "kernel.s") (← demo.fetch) (text := true) fun exe =>
    proc (quiet := true) {
      cmd := exe.toString, args := #["--examples", "viewer", dir.toString] }
  buildO (dir / "viewer.o") asm

lean_exe mandelbrot where
  root := `LeanGen.Examples.Mandelbrot.Viewer.Live
  moreLinkObjs := #[mandelbrotKernel]

lean_exe generateNativeTests where
  root := `LeanGenTests.VerifiedC.GenNative

target bufferKernels pkg : System.FilePath := do
  unless nativeHost do
    error "Native tests require x86-64 Linux."
  let some generator := pkg.findLeanExe? `generateNativeTests | error "Missing generateNativeTests"
  let dir := pkg.irDir / "native"
  let asm ← buildFileAfterDep (dir / "kernels.s") (← generator.fetch) (text := true) fun exe => do
    IO.FS.createDirAll dir
    proc (quiet := true) { cmd := exe.toString, args := #[(dir / "kernels.s").toString] }
  buildO (dir / "kernels.o") asm

lean_exe nativeFixtures where
  root := `LeanGenTests.VerifiedC.Native
  moreLinkObjs := #[mandelbrotKernel, bufferKernels]

@[default_target] lean_exe leanGenTest where
  root := `LeanGenTests.VerifiedC
  needs := #[`+LeanGenTests:olean] ++
    if nativeHost then #[`@/nativeFixtures]
    else #[`+LeanGenTests.VerifiedC.Native:olean, `@/generateNativeTests]
