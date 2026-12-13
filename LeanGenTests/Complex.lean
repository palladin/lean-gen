import LeanGenTests.Scalars
import LeanGen.Examples.Mandelbrot
import LeanGen.Examples.Mandelbrot.Viewer.Frames

/-! Native differential checks for complex expressions, escape times and full frames. -/

set_option autoImplicit false

namespace LeanGenTests.Complex

open LeanGen LeanGen.Testing LeanGen.Examples.Mandelbrot

private abbrev Inputs := Float32 × Float32 × Float32 × Float32

private structure Case (C : Cde) where
  name : String
  op : C.C32 .empty → C.C32 .empty → C.Exp .empty .f32
  spec : Float32 → Float32 → Float32 → Float32 → Float32

private def casesFor (C : Cde) : Array (Case C) :=
  let flag := fun p => C.cond p (C.lit (k := .f32) 1) (C.lit 0)
  let dot := fun (a b c d : Float32) => a.toFloat * c.toFloat + b.toFloat * d.toFloat
  #[
    ⟨"c32_neg_re", fun z _ => (-z).real, fun a _ _ _ => -a⟩,
    ⟨"c32_neg_im", fun z _ => (-z).imag, fun _ b _ _ => -b⟩,
    ⟨"c32_conj", fun z _ => z.conj.imag, fun _ b _ _ => -b⟩,
    ⟨"c32_add_re", fun z w => (z + w).real, fun a _ c _ => a + c⟩,
    ⟨"c32_add_im", fun z w => (z + w).imag, fun _ b _ d => b + d⟩,
    ⟨"c32_sub_re", fun z w => (z - w).real, fun a _ c _ => a - c⟩,
    ⟨"c32_sub_im", fun z w => (z - w).imag, fun _ b _ d => b - d⟩,
    ⟨"c32_mul_re", fun z w => (z * w).real, fun a b c d => a * c - b * d⟩,
    ⟨"c32_mul_im", fun z w => (z * w).imag, fun a b c d => a * d + b * c⟩,
    ⟨"c32_div_re", fun z w => (z / w).real, fun a b c d =>
      (dot a b c d / dot c d c d).toFloat32⟩,
    ⟨"c32_div_im", fun z w => (z / w).imag, fun a b c d =>
      ((b.toFloat * c.toFloat - a.toFloat * d.toFloat) / dot c d c d).toFloat32⟩,
    ⟨"c32_scale_re", fun z w => (z.scale w.real).real, fun a _ c _ => c * a⟩,
    ⟨"c32_scale_im", fun z w => (z.scale w.real).imag, fun _ b c _ => c * b⟩,
    ⟨"c32_norm", fun z _ => z.norm2, fun a b _ _ => a * a + b * b⟩,
    ⟨"c32_phase", fun z _ => z.arg, fun a b _ _ => Float32.atan2 b a⟩,
    ⟨"c32_eq", fun z w => flag (z.equal w), fun a b c d => if a == c && b == d then 1 else 0⟩,
    ⟨"c32_lt", fun z w => flag (z.lt w), fun a b c d => if a * a + b * b < c * c + d * d then 1 else 0⟩,
    ⟨"c32_gt", fun z w => flag (z.gt w), fun a b c d => if a * a + b * b > c * c + d * d then 1 else 0⟩]

private def checkArithmetic (dir : System.FilePath) (runner : NativeCall.Runner)
    (config : Configuration) : IO Nat := do
  let C := runner.compiler.backend
  let cases := casesFor C
  let kernels := cases.map fun c =>
    (c.name, fun xs : runner.compiler.ArrayArg 0 .f32 =>
      let get := fun i => C.getAtIndex xs i
      (C.complex (get (C.index 0)) (get (C.index 1))).letL fun z =>
        (C.complex (get (C.index 2)) (get (C.index 3))).letL fun w => C.ret (c.op z w))
  let compiled ← NativeCall.compileArray dir runner .f32 .f32 kernels
  let _ : Plausible.Arbitrary Float32 := ⟨scalarGen .f32⟩
  let _ : Plausible.Shrinkable Float32 := shrinkScalar .f32
  let tiny := Float32.ofBits 1
  let huge := Float32.ofBits 0x7f7fffff
  let fixed : Array Inputs := #[(3,4,0,5), (3,4,3,4), (-1,-0.0,1,0), (0,-0.0,0,0),
    (tiny,0,tiny,0), (huge,huge,huge,huge), (1,2,-3,4), (0/0,1,1,0), (1,2,1/0,0)]
  let mut count := 0
  for (c,i) in cases.zipIdx do
    let test : Differential Inputs Nat (NativeCall.ArrayArgs Float32) Float32 := {
      spec := fun (a,b,u,v) => observe .f32 (c.spec a b u v)
      adapter := ⟨fun (a,b,u,v) => ⟨i, #[a,b,u,v]⟩, .ok ∘ observe .f32⟩
      invokeMany := compiled.invokeMany }
    count := count + (← checkReport c.name compiled runner config test (← test.run config fixed))
  return count

private abbrev Pixel := Float32 × Float32 × UInt32

private def pixel : Plausible.Gen Pixel := do
  let x ← Plausible.Gen.choose Nat 0 3072 (by decide)
  let y ← Plausible.Gen.choose Nat 0 2560 (by decide)
  let limit ← Plausible.Gen.choose Nat 0 128 (by decide)
  return (x.val.toUInt32.toFloat32 / 1024 - 2, y.val.toUInt32.toFloat32 / 1024 - 1.25,
    limit.val.toUInt32)

#guard Spec.escape 0 0 24 == 24
#guard Spec.escape (-2) 0 24 == 24
#guard Spec.escape 1 0 24 == 3
#guard Spec.escape 2 0 24 == 2
#guard Spec.escape 3 0 24 == 1

private def encodePixels (pixels : Array UInt32) : ByteArray :=
  pixels.foldl (init := ByteArray.emptyWithCapacity (4 * pixels.size)) fun a (rgb : UInt32) =>
    (((a.push rgb.toUInt8).push (rgb >>> 8).toUInt8).push (rgb >>> 16).toUInt8).push (rgb >>> 24).toUInt8

/-- Exercise the full renderer at both zoom extremes, in transit and at
random phases. An extra pixel detects writes beyond the frame. -/
private def checkFrames (dir : System.FilePath) (runner : NativeCall.Runner)
    (config : Configuration) : IO Nat := do
  let compiled ← NativeCall.compileProc dir runner "mandelbrot_frame"
    (Kernel.frameProc runner.compiler.top)
  let n := width * height
  let blank := Array.replicate (n + 1) (0xdeadbeef : UInt32)
  let _ : Plausible.Arbitrary Float := ⟨do
    let i ← Plausible.Gen.choose Nat 0 65535 (by decide)
    return i.val.toUInt32.toFloat / 65536⟩
  let _ : Plausible.Shrinkable Float := shrinkScalar .f64
  let test : Differential Float (Array UInt32) (Float × Array UInt32) (UInt64 × Array UInt32) := {
    spec := Spec.frame
    adapter := ⟨fun phase => (phase, blank), fun (count, output) => do
      unless count == n.toUInt64 do throw "Incorrect frame size"
      unless output[n]? == some 0xdeadbeef do throw "Frame overrun"
      return output.pop⟩
    invokeMany := compiled.invokeMany }
  let config := { config with numTests := min config.numTests 4 }
  let phases : Array Float := #[0, 0.25, 0.5, 0.75]
  let checked ← checkReport "mandelbrot_frame" compiled runner config test (← test.run config phases)
  -- Exercise the viewer's actual linked entry, including the fused scalar call.
  let initial := encodePixels blank
  let fast : Differential Float ByteArray Float ByteArray := {
    spec := fun phase => encodePixels ((Spec.frame phase).push 0xdeadbeef)
    adapter := ⟨id, Except.ok⟩
    invokeMany := fun inputs => inputs.mapM (fun p => Frames.render p initial) }
  let report ← fast.run config phases
  if let some failure := report.failure then
    throw <| IO.userError s!"Optimized Mandelbrot mismatch at phase {failure.input}, seed {config.seed}"
  return checked + report.checked

def check (dir : System.FilePath) (runner : NativeCall.Runner) (config : Configuration) :
    IO Nat := do
  let count := (← checkArithmetic dir runner config) + (← checkFrames dir runner config)
  let compiled ← NativeCall.compileProc dir runner "mandelbrot" (Kernel.escapeProc runner.compiler.top)
  let _ : Plausible.Arbitrary Pixel := ⟨pixel⟩
  let _ : Plausible.Shrinkable Float32 := shrinkScalar .f32
  let _ : Plausible.Shrinkable UInt32 := shrinkScalar .u32
  let test : Differential Pixel UInt32 Pixel UInt32 := {
    spec := fun (x,y,n) => Spec.escape x y n
    adapter := ⟨id, .ok⟩
    invokeMany := compiled.invokeMany }
  let fixed : Array Pixel := #[(0,0,0), (0,0,50), (-2,0,50), (1,0,50), (2,0,50),
    (0,1,50), (-0.75,0.1,100), (-0.75,-0.1,100), (3,0,0xffffffff), (0/0,1,5), (1/0,0,5)]
  return count + (← checkReport "mandelbrot" compiled runner config test (← test.run config fixed))

end LeanGenTests.Complex
