import LeanGen.Examples.Mandelbrot.Kernel
import LeanGen.Testing.NativeCall

/-! A text display of the first frame from the native Mandelbrot kernel. -/

set_option autoImplicit false

namespace LeanGen.Examples.Mandelbrot

def preview (directory : System.FilePath) : IO String := do
  let runner ← Testing.NativeCall.runner
  let program ← Testing.NativeCall.compileProc directory runner "mandelbrot_frame"
    (Kernel.frameProc runner.compiler.top)
  let #[(written, pixels)] ← program.invokeMany #[(0, Array.replicate (width * height) 0)]
    | throw <| IO.userError "Missing Mandelbrot preview"
  unless written.toNat == width * height && pixels.size == written.toNat do
    throw <| IO.userError "Incomplete Mandelbrot preview"
  let shades := "@%#*+=-:. ".toList.toArray
  let mut result := ""
  let columns := 80
  let rows := 25
  for row in [:rows] do
    if row != 0 then result := result.push '\n'
    for col in [:columns] do
      let i := (row * height / rows) * width + col * width / columns
      let rgb := pixels[i]!.toNat
      let brightness := (rgb % 256) + (rgb / 256 % 256) + (rgb / 65536 % 256)
      result := result.push shades[brightness * shades.size / 768]!
  return result

end LeanGen.Examples.Mandelbrot
