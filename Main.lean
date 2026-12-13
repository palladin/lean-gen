import LeanGen.Examples
import LeanGen.Examples.Mandelbrot.Viewer.Compile
import LeanGen.Examples.Mandelbrot.Viewer.Preview

set_option autoImplicit false

open LeanGen.Examples.Mandelbrot in
def main (args : List String) : IO Unit := do
  let (target, paths) ← match args with
    | "--target" :: arch :: paths => pure (← IO.ofExcept (LeanGen.NativeTarget.parse arch), paths)
    | _ => pure (← IO.ofExcept LeanGen.NativeTarget.host, args)
  let (suite, paths) := match paths with
    | "--examples" :: name :: rest => (name, rest)
    | _ => ("benchmarks", paths)
  if let ("mandelbrot", ["--viewer", path]) := (suite, paths) then
    let (fast, ref) ← IO.ofExcept (Viewer.compile target)
    let assembly ← LeanGen.Testing.NativeCall.renderWritable target [.base .f64] .u32 .u64
      #[fast, ref] #[(Optimized.sample target.compiler).function]
    IO.FS.createDirAll path
    IO.FS.writeFile (System.FilePath.mk path / "viewer.s") assembly
    return
  let (preview, paths) := match suite, paths with
    | "mandelbrot", "--preview" :: rest => (true, rest)
    | _, _ => (false, paths)
  unless paths.length ≤ 1 && !paths.any (·.startsWith "--") do
    throw <| IO.userError ("Usage: lean-gen-demo [--target aarch64|x86_64] " ++
      "[--examples benchmarks|rle|sdr|mandelbrot [--preview]] [directory]")
  if preview && target != (← IO.ofExcept LeanGen.NativeTarget.host) then
    throw <| IO.userError "The Mandelbrot preview runs the native kernel. Select the host target."
  let program ← IO.ofExcept <| match suite with
    | "benchmarks" => LeanGen.Examples.compileModule target.compiler
    | "rle" => LeanGen.Examples.Strymonas.RunLengthEncoding.compileModule target.compiler
    | "sdr" => LeanGen.Examples.SDR.compileModule target.compiler
    | "mandelbrot" => LeanGen.Examples.Mandelbrot.compileModule target.compiler
    | _ => .error s!"Unknown example collection '{suite}'. Choose benchmarks, rle, sdr or mandelbrot."
  let directory : System.FilePath := paths.headD "build/example"
  IO.FS.createDirAll directory
  let path := directory / "kernel.s"
  target.writeAssembly program path
  IO.println s!"Generated {path} for {target}"
  if preview then IO.println (← LeanGen.Examples.Mandelbrot.preview directory)
