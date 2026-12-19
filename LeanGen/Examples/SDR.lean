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
See `LeanGenTests/SDR.lean` for reference cases and `LeanGenTests/VerifiedC/Buffers.lean` for native checks.
-/
