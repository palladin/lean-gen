/-! Measured frame rate for the SDL window title. -/

set_option autoImplicit false

namespace LeanGen.Examples.Mandelbrot

structure Fps where
  startMs : Nat
  frames : Nat := 0
  label : String := "--.- FPS"

namespace Fps

/-- Count completed frames using the monotonic clock, including time spent
presenting the image. Round the measured rate to the nearest tenth. -/
def tick (meter : Fps) (nowMs : Nat) : Fps :=
  let elapsed := nowMs - meter.startMs
  let frames := meter.frames + 1
  if elapsed < 1000 then { meter with frames } else
    let tenths := (frames * 10000 + elapsed / 2) / elapsed
    { startMs := nowMs, label := s!"{tenths / 10}.{tenths % 10} FPS" }

end Fps
end LeanGen.Examples.Mandelbrot
