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
    for i in [:count] do
      let x := expected[i]!
      for j in [:4] do
        unless pixels[4 * i + j]! == (x >>> (8 * j).toUInt32).toUInt8 do
          throw (IO.userError s!"{name} frame differs at {ms} ms, pixel {i}, byte {j}")
    unless pixels.extract (4 * count) pixels.size == original.extract (4 * count) original.size do
      throw (IO.userError s!"The {name} renderer wrote past the frame")
  unless original.data.all (· == 0x7f) do
    throw (IO.userError "A renderer modified a shared buffer")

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
  IO.println "Mandelbrot points, reference and optimized frames agree with the spec across a clock wrap"
