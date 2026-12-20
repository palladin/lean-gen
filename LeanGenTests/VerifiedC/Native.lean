import LeanGen.Examples.Mandelbrot.Spec
import LeanGen.Examples.Mandelbrot.Viewer.Frames
import LeanGenTests.VerifiedC.Buffers
import LeanGenTests.Fixtures.Procedures.Spec
import LeanGenTests.Fixtures.Memory.Spec

/-! Call the actual x86-64 entries using the same Lean runtime as the viewer. -/

set_option autoImplicit false

open LeanGen.Examples.Mandelbrot

@[extern "mandelbrot"]
private opaque escape (x y limit : UInt32) : UInt32

@[extern "test_mandelbrot_frame"]
private opaque referenceFrame (phaseBits : UInt64) (output : ByteArray) : ByteArray

@[extern "test_guard"] private opaque guardLoop (x : UInt64) : UInt64
@[extern "test_div"] private opaque quotient (x y : UInt64) : UInt64
@[extern "test_rem"] private opaque remainder (x y : UInt64) : UInt64
@[extern "test_shl"] private opaque shl (x y : UInt64) : UInt64
@[extern "test_shr"] private opaque shr (x y : UInt64) : UInt64
@[extern "test_sar"] private opaque sar (x y : UInt64) : UInt64
@[extern "square_plus_one"] private opaque squarePlusOne (x : UInt64) : UInt64
@[extern "retarget"] private opaque retarget (x y : UInt32) : UInt64
@[extern "particle_moment"] private opaque particle (x y mass : UInt32) : UInt32
@[extern "inline_matrix"] private opaque matrix (x : UInt64) : UInt64

open LeanGenTests.Fixtures in
private def checkWords : IO Unit := do
  let values : Array UInt64 :=
    #[0, 1, 2, 31, 32, 63, 64, 65, 0x7fffffffffffffff, 0x8000000000000000, 0xfffffffffffffffe, 0xffffffffffffffff]
  for x in values do
    unless guardLoop x == x % 8 do throw (IO.userError s!"Loop guard mismatch at {x}")
    let rows := Vector.ofFn fun r : Fin 2 =>
      Vector.ofFn fun c : Fin 3 => x + (10 * (r.val + 1) + c.val).toUInt64
    unless matrix x == Memory.Spec.matrixAt rows 1 2 &&
        squarePlusOne x == Procedures.Spec.squarePlusOne x do
      throw (IO.userError s!"Matrix or linked call mismatch at {x}")
    for y in values do
      let a := x.toInt64
      let b := y.toInt64
      unless quotient x y == (a / b).toUInt64 && remainder x y == (a % b).toUInt64 do
        throw (IO.userError s!"Signed division or remainder mismatch at {a}, {b}")
      unless shl x y == x <<< y && shr x y == x >>> y && sar x y == (a >>> b).toUInt64 do
        throw (IO.userError s!"Shift mismatch at {x}, {y}")
      let (first, second) := Memory.Spec.retarget x.toUInt32 y.toUInt32
      unless retarget first second == (first.toUInt64 <<< 32) + second.toUInt64 do
        throw (IO.userError s!"Pointer retargeting mismatch at {x}, {y}")
      let mass : Float32 := 1.5
      unless particle first second mass.toBits == (Memory.Spec.particleMoment first second mass).toBits do
        throw (IO.userError s!"Nested record mismatch at {x}, {y}")
  IO.println "Signed arithmetic, shifts, linked calls, nested storage and aliasing checks passed"

private def checkPixels (name : String) (ms : UInt64) (expected : Array UInt32)
    (pixels : ByteArray) : IO Unit := do
  for i in [:expected.size] do
    let x := expected[i]!
    for j in [:4] do
      unless pixels[4 * i + j]! == (x >>> (8 * j).toUInt32).toUInt8 do
        throw (IO.userError s!"{name} frame differs at {ms} ms, pixel {i}, byte {j}")

private def checkFrame (ms : UInt64) : IO Unit := do
  let count := width * height
  let original := ByteArray.mk (Array.replicate (4 * count + 4) 0x7f)
  let phase := Spec.phaseAt ms
  let expected := Spec.frame phase
  let reference := referenceFrame phase.toBits original.markLinear
  let optimized ← Frames.render ms original
  for (name, pixels) in #[("reference", reference), ("optimized", optimized)] do
    unless expected.size == count && pixels.size == original.size do
      throw (IO.userError s!"Unexpected {name} frame size")
    checkPixels name ms expected pixels
    unless pixels.extract (4 * count) pixels.size == original.extract (4 * count) original.size do
      throw (IO.userError s!"The {name} renderer wrote past the frame")
  unless original.data.all (· == 0x7f) do
    throw (IO.userError "A renderer modified a shared buffer")

/-- Exercise the live loop with an exact-size buffer and a clock that jumps
backwards and repeats. The window checks the image it actually receives. -/
private def checkViewer (run : Window IO ByteArray → IO Nat → IO Unit) : IO Unit := do
  -- Each pair holds the animation and FPS readings for one frame.
  let samples := #[(periodMs - 1, periodMs), (0, periodMs + 1), (0, periodMs + 2)]
  let readings := samples.toList.flatMap fun (ms, fps) => [ms.toNat, fps.toNat]
  let times ← IO.mkRef (0 :: readings)
  let nowMs := do
    let time :: rest ← times.get | throw (IO.userError "Unexpected extra clock read")
    times.set rest
    return time
  let shown ← IO.mkRef 0
  let window : Window IO ByteArray := {
    create := fun _ _ _ => pure ()
    close := pure ()
    shouldQuit := do return (← times.get).isEmpty
    present := fun pixels => do
      let i ← shown.get
      let some (ms, _) := samples[i]? | throw (IO.userError "Unexpected extra frame")
      unless pixels.size == 4 * width * height do throw (IO.userError "Invalid frame size")
      checkPixels "viewer" ms (Spec.frame (Spec.phaseAt ms)) pixels
      shown.set (i + 1)
    setTitle := fun _ => pure ()
  }
  run window nowMs
  unless (← shown.get) == samples.size && (← times.get).isEmpty do
    throw (IO.userError "Unexpected presentation or clock read count")

def main : IO Unit := do
  checkWords
  LeanGenTests.VerifiedC.Buffers.run
  let points : Array (Float32 × Float32 × UInt32) :=
    #[(0, 0, 0), (0, 0, 50), (-2, 0, 50), (1, 0, 50), (2, 0, 50),
      (0, 1, 50), (-0.75, 0.1, 100), (-0.75, -0.1, 100), (3, 0, 0xffffffff),
      (0 / 0, 1, 5), (1 / 0, 0, 5)]
  for (x, y, limit) in points do
    unless escape x.toBits y.toBits limit == Spec.escape x y limit do
      throw (IO.userError s!"Mandelbrot mismatch at {x}, {y} with limit {limit}")
  for ms in #[0, 5625, 15001] do checkFrame ms
  checkViewer fun window clock => Spec.demo window clock Frames.canvas Frames.empty
  checkViewer fun window clock => Spec.demoWith window clock Frames.render Frames.empty
  IO.println "Mandelbrot points, reference, optimized and live frames agree with the spec"
