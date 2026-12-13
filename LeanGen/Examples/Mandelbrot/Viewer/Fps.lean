/-! A display-only frame counter for the raw bgr0 video sent to ffplay. -/

set_option autoImplicit false

namespace LeanGen.Examples.Mandelbrot

structure Fps where
  startMs : Nat
  frames : Nat := 0
  label : String := "--.- FPS"

namespace Fps

/-- Count completed frames using the monotonic clock, including time spent
waiting for playback. Round the measured rate to the nearest tenth. -/
def tick (meter : Fps) (nowMs : Nat) : Fps :=
  let elapsed := nowMs - meter.startMs
  let frames := meter.frames + 1
  if elapsed < 1000 then { meter with frames } else
    let tenths := (frames * 10000 + elapsed / 2) / elapsed
    { startMs := nowMs, label := s!"{tenths / 10}.{tenths % 10} FPS" }

-- Three bits per row, top to bottom. This also works without ffplay's drawtext filter.
private def glyph : Char → Nat
  | '0' => 0b111_101_101_101_111
  | '1' => 0b010_110_010_010_111
  | '2' => 0b111_001_111_100_111
  | '3' => 0b111_001_111_001_111
  | '4' => 0b101_101_111_001_001
  | '5' | 'S' => 0b111_100_111_001_111
  | '6' => 0b111_100_111_101_111
  | '7' => 0b111_001_010_010_010
  | '8' => 0b111_101_111_101_111
  | '9' => 0b111_101_111_001_111
  | 'F' => 0b111_100_110_100_100
  | 'P' => 0b111_101_111_100_100
  | '.' => 0b000_000_000_000_010
  | '-' => 0b000_000_111_000_000
  | _ => 0

/-- Add the readout only after the renderer has returned its pixels. -/
def overlay (meter : Fps) (width : Nat) (pixels : ByteArray) : ByteArray := Id.run do
  if width < 8 * meter.label.length + 8 || pixels.size < 4 * width * 20 then return pixels
  let mut out := pixels
  for (c, i) in meter.label.toList.zipIdx do
    let bits := glyph c
    let ink : UInt32 := if c.isAlpha then 0x85ffe4 else 0xffffff
    -- Double the 3 × 5 glyphs and share a one-cell margin between neighbours.
    for y in [:14] do
      for x in [:10] do
        let row := y / 2
        let col := x / 2
        let lit := 1 ≤ row && row ≤ 5 && 1 ≤ col && col ≤ 3 && bits.testBit (18 - 3 * row - col)
        let rgb := if lit then ink else 0x091323
        let j := 4 * ((6 + y) * width + 6 + 8 * i + x)
        out := ((out.set! j rgb.toUInt8).set! (j+1) (rgb >>> 8).toUInt8).set! (j+2)
          (rgb >>> 16).toUInt8
  return out

end Fps
end LeanGen.Examples.Mandelbrot
