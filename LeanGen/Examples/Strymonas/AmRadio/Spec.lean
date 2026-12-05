/-! Finite sample references for the rate conversion and modulation stages in `am_radio.ml`.
The upstream rate ratio is an integer greater than one. -/

set_option autoImplicit false

namespace LeanGen.Examples.Strymonas.AmRadio.Spec

/-- Repeat each message sample by the integral carrier/message rate ratio. -/
def upsample {α : Type} (factor : Nat) (samples : List α) : List α :=
  samples |>.flatMap (List.replicate factor)

/-- Upstream keeps the last sample of each complete group. -/
def decimate {α : Type} (factor : Nat) (samples : List α) : List α :=
  samples
    |>.zipIdx 1
    |>.filterMap fun (sample, i) => if i % factor == 0 then some sample else none

/-- Supply the two finite signals and their rate ratio. The shorter signal determines the output. -/
def amModulate (factor : Nat) (mu : Float32) (message carrier : List Float32) : List Float32 :=
  message
    |> upsample factor
    |>.zipWith (fun m c => (1 + mu * m) * c) carrier

def demodulate (factor : Nat) (samples : List Float32) : List Float32 :=
  samples
    |>.map (fun x => if x > 0 then x else 0)
    |> decimate factor

end LeanGen.Examples.Strymonas.AmRadio.Spec
