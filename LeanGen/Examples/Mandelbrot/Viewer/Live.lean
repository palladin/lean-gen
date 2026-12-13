import LeanGen.Examples.Mandelbrot.Viewer.Frames
import LeanGen.Examples.Mandelbrot.Viewer.Fps

/-! Feed one complete frame at a time to ffplay. -/

set_option autoImplicit false

open LeanGen.Examples.Mandelbrot in
def main : IO UInt32 := do
  let args := #["-loglevel", "error", "-nostats", "-autoexit", "-an",
    "-sync", "video", "-noframedrop",
    -- Closing the window can interrupt ffplay partway through a frame on the pipe.
    "-fflags", "+discardcorrupt",
    "-window_title", s!"Mandelbrot · {width}×{height}", "-x", "1024", "-y", "640",
    "-f", "rawvideo", "-pixel_format", "bgr0", "-video_size", s!"{width}x{height}",
    "-framerate", "60", "-probesize", "32", "-i", "pipe:0"]
  let (input, player) ← try
      (← IO.Process.spawn { cmd := "ffplay", args, stdin := .piped }).takeStdin
    catch err =>
      throw <| IO.userError s!"Cannot start ffplay. Install FFmpeg with ffplay enabled.\n{err}"
  IO.println "Mandelbrot · Optimized Cde · Press Q to quit"
  let frameBytes := 4 * width * height
  let periodMs := 15000
  let start ← IO.monoMsNow
  let mut fps : Fps := { startMs := start }
  try
    repeat
      let now ← IO.monoMsNow
      let elapsed := now - start
      let phase := (elapsed % periodMs).toUInt32.toFloat / periodMs.toUInt32.toFloat
      let pixels ← Frames.frame phase
      unless pixels.size == frameBytes do
        throw <| IO.userError s!"Received {pixels.size} bytes, expected {frameBytes} per frame"
      fps := fps.tick (← IO.monoMsNow)
      input.write (fps.overlay width pixels)
      input.flush
      let remaining := now + 17 - (← IO.monoMsNow)
      if remaining > 0 then IO.sleep remaining.toUInt32
  catch err =>
    unless err matches .resourceVanished .. do throw err
  player.wait
