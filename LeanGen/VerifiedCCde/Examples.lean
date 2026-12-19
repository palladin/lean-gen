import LeanGen.VerifiedCCde.Collection
import LeanGen.Examples

/-! Export the example kernels with the verified C compiler's x86-64 Linux ABI.
Each array argument is a length followed by a pointer to its unsigned storage type. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde
open Examples

def unary (name : String) (body : (C : Cde) → {n : Cde.Dim} →
    C.Exp .empty (.array n .i32) → C.Stm .empty .i64) : Export :=
  .kernel (ps := [.array .i32]) (r := .i64) name fun C =>
    C.argArray .read "input" fun xs => C.procBody (body C xs)

def pair {α : Type} (e : Strymonas.PairExample .i32 .i64 α) : Export :=
  .kernel (ps := [.array .i32, .array .i32]) (r := .i64) e.name fun C =>
    C.argArray .read "left" fun xs =>
      C.argArray .read "right" fun ys => C.procBody (e.program C xs ys)

open Strymonas.Benchmarks in
def benchmarkExports : Array Export :=
  let single := #[unary "sum_squares" Kernel.sumOfSquares, unary "sum" Kernel.sum,
    unary "sum_squares_even" Kernel.sumOfSquaresEven]
  single ++ Strymonas.wordPairs.map pair ++ Strymonas.bytePairs.map pair

open Strymonas.RunLengthEncoding in
def rleExports : Array Export :=
  #[.writable "rle_encode" Kernel.encodeProc,
    .writable "rle_decode" Kernel.decodeProc,
    .writable "rle_apples" Kernel.applesProc]

open SDR in
def radioExports : Array Export :=
  #[
    .writable "am_upsample" (fun C => AmRadio.Kernel.upsampleProc C 2),
    .writable "am_decimate" (fun C => AmRadio.Kernel.decimateProc C 2),
    .writable "am_modulate" (fun C => AmRadio.Kernel.amModulateProc C 2 0.5),
    .writable "am_demodulate" (fun C => AmRadio.Kernel.demodulateProc C 2),
    .writable "averages_3" (fun C => SlidingWindow.Kernel.averagesProc C 3),
    .writable "scaled_odd" SlidingWindow.Kernel.scaledOddProc,
    .writable "indexed_odd" SlidingWindow.Kernel.indexedOddProc,
    .writable "fir_2_1" (fun C => StreamItFm.Kernel.firFilterProc C #[2,1] 1),
    .writable "fm_mono" StreamItFm.Kernel.monauralizeProc,
    .writable "fm_demod" (fun C => StreamItFm.Kernel.fmDemodulatorProc C 2),
    .writable "fm_quadrature" (fun C => GnuRadioFm.Kernel.demodQuadFmProc C 1.5)]

open Mandelbrot in
def fractalExports : Array Export :=
  #[.kernel "mandelbrot" Kernel.escapeProc.build,
    .writable "mandelbrot_frame" Kernel.frameProc]

def benchmarkFunctions := benchmarkExports.mapM Export.build
def rleFunctions := rleExports.mapM Export.build
def radioFunctions := radioExports.mapM Export.build
def fractalFunctions := fractalExports.mapM Export.build

def benchmarks := compileCollection benchmarkExports
def rle := compileCollection rleExports
def radio := compileCollection radioExports
def fractal := compileCollection fractalExports

def examples : String → Except String Checked
  | "benchmarks" => benchmarks
  | "rle" => rle
  | "sdr" => radio
  | "mandelbrot" => fractal
  | s => .error s!"Unknown collection '{s}'. Choose benchmarks, rle, sdr or mandelbrot."

end LeanGen.VerifiedCCde
