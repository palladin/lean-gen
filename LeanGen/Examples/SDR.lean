import LeanGen.Kraken.Compiler
import LeanGen.Examples.SDR.AmRadio.Correctness
import LeanGen.Examples.SDR.SlidingWindow.Correctness
import LeanGen.Examples.SDR.StreamItFm.Correctness
import LeanGen.Examples.SDR.GnuRadioFm.Correctness

/-!
# Software-defined radio

Finite Lean examples following Kobayashi and Kiselyov,
[Complete Stream Fusion for Software-Defined Radio](https://okmij.org/ftp/meta-programming/SDR.pdf).

* §2 — `AmRadio` repeats message samples, modulates a carrier and rectifies the result.
* §3 — `SlidingWindow` illustrates full windows. `StreamItFm.Spec.firFilter` applies weighted windows.
* §4.1 — `StreamItFm` works with real samples and decimates the filtered output.
* §4.2 — `GnuRadioFm` measures phase changes between successive complex samples.

Each directory contains a specification, a final kernel and a proof about its output buffer.
See `LeanGenTests/SDR.lean` for reference cases and `LeanGenTests/Outputs.lean` for native checks.
-/

set_option autoImplicit false

namespace LeanGen.Examples.SDR

def F32Math.native (g : Native.Generator) : F32Math g.top.toCde where
  atan := CdeTop.Link.unary (.op "atan") fun x => ⟨do g.fp .f32 .atan (← x.run) (.literal 0)⟩
  atan2 := CdeTop.Link.binary (.op "atan2") fun y x => ⟨do g.fp .f32 .atan2 (← y.run) (← x.run)⟩

/-- A finite-sample example module. The rate ratio, window widths, filter weights
and gains are fixed here when generating code. Input lengths are runtime arguments. -/
def compileModule (g : Native.Generator) : Except String (Native.Module g.D) := do
  let C := g.top
  g.verify id #[
    ← g.compileProc "am_upsample" (AmRadio.Kernel.upsampleProc C 2),
    ← g.compileProc "am_decimate" (AmRadio.Kernel.decimateProc C 2),
    ← g.compileProc "am_modulate" (AmRadio.Kernel.amModulateProc C 2 0.5),
    ← g.compileProc "am_demodulate" (AmRadio.Kernel.demodulateProc C 2),
    ← g.compileProc "averages_3" (SlidingWindow.Kernel.averagesProc C 3),
    ← g.compileProc "scaled_odd" (SlidingWindow.Kernel.scaledOddProc C),
    ← g.compileProc "indexed_odd" (SlidingWindow.Kernel.indexedOddProc C),
    ← g.compileProc "fir_2_1" (StreamItFm.Kernel.firFilterProc C #[2,1] 1),
    ← g.compileProc "fm_mono" (StreamItFm.Kernel.monauralizeProc C),
    ← g.compileProc "fm_demod" (StreamItFm.Kernel.fmDemodulatorProc C (F32Math.native g) 2),
    ← g.compileProc "fm_quadrature" (GnuRadioFm.Kernel.demodQuadFmProc C (F32Math.native g) 1.5)]

end LeanGen.Examples.SDR
