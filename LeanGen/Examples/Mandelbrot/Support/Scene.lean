/-! Fixed inputs to the Mandelbrot animation, shared by the spec and the Cde kernels. -/

set_option autoImplicit false

namespace LeanGen.Examples.Mandelbrot

/-- The 1024 × 640 viewer scales each rendered pixel by two. -/
def width : Nat := 512
def height : Nat := 320
def limit : UInt32 := 128
def periodMs : UInt64 := 15000

private def ramp : Array (Float × UInt32) :=
  #[(0, 0x071129), (0.065, 0x0b1957), (0.165, 0x1145a0), (0.258, 0x027fa9),
    (0.345, 0x23dbce), (0.403, 0xa6ffe5), (0.438, 0xfff0be), (0.495, 0xffb647),
    (0.570, 0xf15435), (0.656, 0xac234b), (0.775, 0x41124a), (0.895, 0x110e33),
    (1, 0x071129)]

/-- A cyclic color table sampled at generation time, in 0x00RRGGBB order. -/
def palette : Vector UInt32 256 := Vector.ofFn fun i : Fin 256 => Id.run do
  let x := i.val.toUInt32.toFloat / 256
  let mut prev := ramp[0]!
  for stop in ramp do
    if x < stop.1 then
      let f := (x - prev.1) / (stop.1 - prev.1)
      let t := f * (0.45 + f * (1.65 - 1.1 * f))
      let mix := fun shift =>
        let a := ((prev.2 >>> shift) &&& 255).toFloat
        let b := ((stop.2 >>> shift) &&& 255).toFloat
        (a + (b - a) * t).toUInt32 <<< shift
      return mix 16 ||| mix 8 ||| mix 0
    prev := stop
  return ramp[0]!.2

end LeanGen.Examples.Mandelbrot
