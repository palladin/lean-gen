import LeanGen.Cde.Scalar
import LeanGenTests.Fixtures.SumOfSquares.Spec
import LeanGen.Examples.SDR.AmRadio.Spec
import LeanGen.Examples.SDR.SlidingWindow.Spec
import LeanGen.Examples.SDR.StreamItFm.Spec
import LeanGen.Examples.SDR.GnuRadioFm.Spec
import LeanGen.Examples.Strymonas.RunLengthEncoding.Spec

/-! Native output buffers. The first eight bytes contain the capacity on entry and
the number written on return. Unused payload must retain the sentinel pattern. -/

set_option autoImplicit false

namespace LeanGenTests.VerifiedC.Buffers
open LeanGen LeanGen.Examples.SDR

@[extern "test_direct_sum"] private opaque directSum (x : @& ByteArray) : UInt64
@[extern "test_sum_of_squares"] private opaque linkedSum (x : @& ByteArray) : UInt64
@[extern "test_rle_encode"] private opaque rleEncode (x y : @& ByteArray) (out : ByteArray) : ByteArray
@[extern "test_rle_decode"] private opaque rleDecode (x y : @& ByteArray) (out : ByteArray) : ByteArray
@[extern "test_rle_apples"] private opaque rleApples (x y : @& ByteArray) (out : ByteArray) : ByteArray
@[extern "test_am_upsample"] private opaque amUpsample (x y : @& ByteArray) (out : ByteArray) : ByteArray
@[extern "test_am_decimate"] private opaque amDecimate (x y : @& ByteArray) (out : ByteArray) : ByteArray
@[extern "test_am_modulate"] private opaque amModulate (x y : @& ByteArray) (out : ByteArray) : ByteArray
@[extern "test_am_demodulate"] private opaque amDemodulate (x y : @& ByteArray) (out : ByteArray) : ByteArray
@[extern "test_averages_3"] private opaque averages3 (x y : @& ByteArray) (out : ByteArray) : ByteArray
@[extern "test_scaled_odd"] private opaque scaledOdd (x y : @& ByteArray) (out : ByteArray) : ByteArray
@[extern "test_indexed_odd"] private opaque indexedOdd (x y : @& ByteArray) (out : ByteArray) : ByteArray
@[extern "test_fir_2_1"] private opaque fir21 (x y : @& ByteArray) (out : ByteArray) : ByteArray
@[extern "test_fm_mono"] private opaque fmMono (x y : @& ByteArray) (out : ByteArray) : ByteArray
@[extern "test_fm_demod"] private opaque fmDemod (x y : @& ByteArray) (out : ByteArray) : ByteArray
@[extern "test_fm_quadrature"] private opaque fmQuadrature (x y : @& ByteArray) (out : ByteArray) : ByteArray

private def count (n : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 8
  for i in [0:8] do
    out := out.push (n >>> (8 * i)).toUInt8
  return out

private def encode (k : Cde.Scalar) (xs : List k.denote) : ByteArray := Id.run do
  let mut out := count xs.length
  for x in xs do
    let bits := k.toBits x
    for i in [0:k.width / 8] do
      out := out.push (bits >>> (8 * i)).toUInt8
  return out

private def check (name : String) (fn : ByteArray → ByteArray → ByteArray → ByteArray)
    (a b : Cde.Scalar) (xs : List a.denote) (expected : List b.denote)
    (ys : List a.denote := []) : IO Unit := do
  let data := encode b expected
  let padding := fun n => ByteArray.mk (Array.replicate (n * (b.width / 8)) 0xa5)
  for extra in [0, 3] do
    let capacity := expected.length + extra
    let out := count capacity ++ padding capacity
    let result := fn (encode a xs) (encode a ys) out.markLinear
    let want := data ++ padding extra
    unless result == want do
      throw (IO.userError s!"{name} output mismatch with {xs.length} inputs, capacity {capacity}")

open LeanGen.Examples.Strymonas.RunLengthEncoding in
private def codec : IO Unit := do
  for xs in [[], [true], [false, true], List.replicate 254 false ++ [true],
      List.replicate 255 false, List.replicate 510 false ++ [true, false]] do
    check "rle_encode" rleEncode .u8 .u8 (xs.map Bool.toUInt8) (Spec.encode xs)
  for xs in ([[], [0], [1], [254], [255, 0], [1, 0, 2, 255]] : List (List UInt8)) do
    check "rle_decode" rleDecode .u8 .u8 xs ((Spec.decode xs).map Bool.toUInt8)
  for xs in ([[], [41], [0, 0], [41, 41, 42, 42, 41]] : List (List UInt64)) do
    let out := Spec.apples xs |>.flatMap fun (x, n) => [x, n.toUInt64]
    check "rle_apples" rleApples .u64 .u64 xs out

private def windows : IO Unit := do
  for xs in ([[], [1], [1,2], [-3,1,3,7,9], [Int32.minValue, 0, Int32.maxValue]] : List (List Int32)) do
    let zs := xs.map Int32.toInt
    check "averages_3" averages3 .i32 .f64 xs (SlidingWindow.Spec.averages 3 zs)
    check "scaled_odd" scaledOdd .i32 .f64 xs ((SlidingWindow.Spec.scaledOdd zs).map Prod.snd)
    check "indexed_odd" indexedOdd .i32 .i64 xs ((SlidingWindow.Spec.indexedOdd zs).map Int64.ofInt)

private def radio : IO Unit := do
  for xs in ([[], [1], [1,2], [1,2,3,4,5], [1,0,1,-1], [0,-1,1,-2,3,4]] : List (List Float32)) do
    check "am_upsample" amUpsample .f32 .f32 xs (AmRadio.Spec.upsample 2 xs)
    check "am_decimate" amDecimate .f32 .f32 xs (AmRadio.Spec.decimate 2 xs)
    check "am_demodulate" amDemodulate .f32 .f32 xs (AmRadio.Spec.demodulate 2 xs)
    check "fir_2_1" fir21 .f32 .f32 xs (StreamItFm.Spec.firFilter #[2,1] xs.toArray 1).toList
    check "fm_demod" fmDemod .f32 .f32 xs (StreamItFm.Spec.fmDemodulator 2 xs)
    let ys := ([1,-1,1,-1] : List Float32).take (xs.length + 1)
    check "am_modulate" amModulate .f32 .f32 xs (AmRadio.Spec.amModulate 2 0.5 xs ys) ys
    let channels := xs.zip ys
    check "fm_mono" fmMono .f32 .f32 xs (StreamItFm.Spec.monauralize channels) ys
    -- Let the native kernel handle unequal lengths. Only the spec zips the planes.
    check "fm_quadrature" fmQuadrature .f32 .f32 xs
      (GnuRadioFm.Spec.demodQuadFm Float32.atan2 1.5 channels) ys

def run : IO Unit := do
  for xs in ([[], [1,2,3], [65_536], [0xffffffffffffffff, 0x8000000000000000, 7],
      (List.range 128).map Nat.toUInt64] : List (List UInt64)) do
    let expected := Fixtures.SumOfSquares.Spec.sumOfSquares xs
    let input := encode .u64 xs
    unless directSum input == expected && linkedSum input == expected do
      throw (IO.userError "Direct or linked sum-of-squares result differs from the specification")
  codec
  windows
  radio
  IO.println "All 14 RLE and SDR kernels passed exact and padded buffer checks"

end LeanGenTests.VerifiedC.Buffers
