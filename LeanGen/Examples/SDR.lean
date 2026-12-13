import LeanGen.Examples.SDR.AmRadio.Spec
import LeanGen.Examples.SDR.SlidingWindow.Spec
import LeanGen.Examples.SDR.StreamItFm.Spec
import LeanGen.Examples.SDR.GnuRadioFm.Spec

/-!
# Software-defined radio

Finite Lean examples following Kobayashi and Kiselyov,
[Complete Stream Fusion for Software-Defined Radio](https://okmij.org/ftp/meta-programming/SDR.pdf).

* §2 — `AmRadio` repeats message samples, modulates a carrier and rectifies the result.
* §3 — `SlidingWindow` illustrates full windows. `StreamItFm.Spec.firFilter` applies weighted windows.
* §4.1 — `StreamItFm` works with real samples and decimates the filtered output.
* §4.2 — `GnuRadioFm` measures phase changes between successive complex samples.

The specifications operate on supplied samples. See `LeanGenTests/SDR.lean` for reference cases.
-/
