import LeanGen.Examples.SDR
import LeanGen.Examples.Strymonas.RunLengthEncoding.Correctness
import LeanGen.Semantics.Proc
import LeanGenTests.Scalars

/-! Compare the whole sequence returned by each compiled transformation with its ordinary
Lean specification. The runner also checks that none of the input buffers have changed. -/

set_option autoImplicit false

namespace LeanGenTests.Outputs

open LeanGen LeanGen.Testing LeanGen.Examples.SDR
open LeanGen.Examples.Strymonas.RunLengthEncoding

-- Exercise the procedure binders too. Each array has a different runtime dimension.
#guard ((Semantics.runProc "rle_decode" Kernel.decodeProc).toOption.bind fun f =>
  (f #[2, 0] #[9, 9, 9, 9, 9]).toOption) == some (4, #[0, 0, 1, 1, 9])

#guard ((Semantics.runProc "fm_mono" StreamItFm.Kernel.monauralizeProc).toOption.bind fun f =>
  (f #[1, 3] #[3, 7, 0] #[9, 9, 9, 9]).toOption) == some (2, #[2, 5, 9, 9])

private def checkBuffer {Input Args Result : Type} [Repr Input] [Repr Result] [BEq Result]
    [Plausible.Arbitrary Input] [Plausible.Shrinkable Input]
    (runner : NativeCall.Runner) (config : Configuration) (name : String) (k : Cde.Scalar)
    (compiled : NativeCall.Compiled Args (UInt64 × Array k.denote))
    (spec : Input → Result) (capacity : Input → Nat) (args : Input → Array k.denote → Args)
    (lift : List k.denote → Except String Result) (examples : Array Input) : IO Nat := do
  let marker := k.ofBits 0xa5a5a5a5a5a5a5a5
  let test : Differential Input Result Args (UInt64 × Array k.denote) := {
    spec
    adapter := {
      lower := fun xs =>
        let n := capacity xs
        -- Exercise both exact and padded buffers, including zero capacity.
        args xs (Array.replicate (if n % 2 == 0 then n else n + 4) marker)
      liftResult := fun (count, dst) => do
        if count.toNat > dst.size then throw "kernel returned a length beyond capacity"
        for h : i in [count.toNat:dst.size] do
          unless k.toBits dst[i] == k.toBits marker do throw s!"unexpected write at index {i}"
        lift (dst.extract 0 count.toNat).toList }
    invokeMany := compiled.invokeMany }
  checkReport name compiled runner config test (← test.run config examples)

private def groups : List UInt64 → Except String (List (UInt64 × Nat))
  | [] => .ok []
  | [_] => .error "incomplete run"
  | x :: n :: rest => (groups rest).map ((x, n.toNat) :: ·)

private def bit : UInt8 → Except String Bool
  | 0 => .ok false
  | 1 => .ok true
  | x => .error s!"invalid bit {x}"

private def codec (dir : System.FilePath) (runner : NativeCall.Runner) (cfg : Configuration) :
    IO Nat := do
  let C := runner.compiler.top
  let enc ← NativeCall.compileProc dir runner "rle_encode" (Kernel.encodeProc C)
  checkRejected enc "no_output_space" (#[1], #[])
  let encoded ← checkBuffer runner cfg "rle_encode" .u8 enc Spec.encode List.length
    (fun bits out => ((bits.map bitByte).toArray, out)) .ok
    #[[], [true], [false], [true,true,false,true,false,false,true], List.replicate 254 false,
      List.replicate 254 false ++ [true], List.replicate 255 false,
      List.replicate 255 false ++ [true], List.replicate 510 false ++ [true,false]]
  let dec ← NativeCall.compileProc dir runner "rle_decode" (Kernel.decodeProc C)
  checkRejected dec "unclosed_run_too_long" (#[255], Array.replicate 254 0)
  let _ : Plausible.Arbitrary (List UInt8) := ⟨Plausible.Gen.listOf do
    let x ← Plausible.Gen.choose Nat 0 31 (by decide)
    if x.val == 0 then return ← scalarGen .u8
    return (x.val % 8).toUInt8⟩
  let decoded ← checkBuffer runner cfg "rle_decode" .u8 dec Spec.decode (fun xs => 255 * xs.length)
    (fun bytes out => (bytes.toArray,out)) (List.mapM bit)
    #[[], [0], [1], [254], [255], [255,255,0], [0,0,1,2], [0,1,2,3,4,0,1,255,0,255,255,0]]
  let runs ← NativeCall.compileProc dir runner "rle_apples" (Kernel.applesProc C)
  checkRejected runs "truncated_pair" (#[41], #[0])
  let _ : Plausible.Arbitrary (List UInt64) := ⟨Plausible.Gen.listOf do
    let x ← Plausible.Gen.choose Nat 0 7 (by decide)
    if x.val == 0 then return ← scalarGen .u64
    return (x.val % 3).toUInt64⟩
  let _ : Plausible.Shrinkable UInt64 := shrinkScalar .u64
  let counted ← checkBuffer runner cfg "rle_apples" .u64 runs (Spec.apples (α := UInt64))
    (fun xs => 2 * xs.length) (fun xs out => (xs.toArray,out)) groups
    #[[], [41], [0,0,0], [0,1,2,3,3], [41,41,41,41,42,42,42,43,43,41]]
  return encoded + decoded + counted

private def windows (dir : System.FilePath) (runner : NativeCall.Runner) (cfg : Configuration) :
    IO Nat := do
  let C := runner.compiler.top
  let _ : Plausible.Arbitrary (List Int32) := ⟨Plausible.Gen.listOf (scalarGen .i32)⟩
  let _ : Plausible.Shrinkable Int32 := shrinkScalar .i32
  let cases : Array (List Int32) := #[[], [1], [1,2], [1,2,3,4,5,6,7], [1,2,3,4,5,6,7,8,9],
    [-1,-3,1,3,-5,7,9], [0,0,0], [Int32.minValue,0,Int32.maxValue],
    [Int32.maxValue,Int32.maxValue,Int32.maxValue,1,1]]
  let mut checked := 0
  for w in ([2,3] : List USize) do
    if hw : 0 < w.toNat then
      let name := s!"averages_{w}"
      let avg ← NativeCall.compileProc dir runner name (SlidingWindow.Kernel.averagesProc C w hw)
      checked := checked + (← checkBuffer runner cfg name .f64 avg
        (fun xs => SlidingWindow.Spec.averages w.toNat (xs.map Int32.toInt) hw)
        List.length (fun xs out => (xs.toArray,out)) .ok cases)
  let scale ← NativeCall.compileProc dir runner "scaled_odd" (SlidingWindow.Kernel.scaledOddProc C)
  let scaled ← checkBuffer runner cfg "scaled_odd" .f64 scale
    (fun xs => SlidingWindow.Spec.scaledOdd (xs.map Int32.toInt))
    List.length (fun xs out => (xs.toArray,out)) (fun ys => .ok ((ys.zipIdx 1).map Prod.swap)) cases
  let index ← NativeCall.compileProc dir runner "indexed_odd" (SlidingWindow.Kernel.indexedOddProc C)
  let indexed ← checkBuffer runner cfg "indexed_odd" .i64 index
    (fun xs => SlidingWindow.Spec.indexedOdd (xs.map Int32.toInt))
    List.length (fun xs out => (xs.toArray,out)) (fun ys => .ok (ys.map Int64.toInt)) cases
  return checked + scaled + indexed

private def signals : Array (List Float32) := #[
  [], [1], [1,2], [1,2,3,4,5], [1,2,3,4,5,6], [1,0,1,-1], [0,-1,1,-2,3,4],
  [-0.0,0,-0.0,0], [Float32.ofBits 0x7f800000,0,Float32.ofBits 0x7fc00042]]

private def channels : Array (List (Float32 × Float32)) := #[
  [], [(1,0)], [(1,3),(-1,1)], [(1,0),(0,1),(1,0)], [(1,0),(0,1),(-1,0),(0,-1),(1,0)],
  [(0,0),(0,0)], [(1,-0.0),(-1,0),(0,-1)]]

private def planes (xs : List (Float32 × Float32)) (out : Array Float32) :=
  ((xs.map Prod.fst).toArray,(xs.map Prod.snd).toArray,out)

private def radio (dir : System.FilePath) (runner : NativeCall.Runner) (cfg : Configuration) :
    IO Nat := do
  let C := runner.compiler.top
  let math := F32Math.native runner.compiler
  let _ : Plausible.Arbitrary Float32 := ⟨scalarGen .f32⟩
  let _ : Plausible.Shrinkable Float32 := shrinkScalar .f32
  let _ : BEq Float32 := ⟨fun x y => observe .f32 x == observe .f32 y⟩
  let args := fun (xs : List Float32) (out : Array Float32) => (xs.toArray,out)
  let mut checked := 0
  let up ← NativeCall.compileProc dir runner "am_upsample" (AmRadio.Kernel.upsampleProc C 3)
  checkRejected up "short_upsample" (#[1], #[0,0])
  checked := checked + (← checkBuffer runner cfg "am_upsample" .f32 up
    (AmRadio.Spec.upsample 3) (fun xs => 3 * xs.length) args .ok signals)
  let down ← NativeCall.compileProc dir runner "am_decimate" (AmRadio.Kernel.decimateProc C 2)
  checked := checked + (← checkBuffer runner cfg "am_decimate" .f32 down
    (AmRadio.Spec.decimate 2) List.length args .ok signals)
  let modulator ← NativeCall.compileProc dir runner "am_modulate"
    (AmRadio.Kernel.amModulateProc C 2 0.5)
  checked := checked + (← checkBuffer runner cfg "am_modulate" .f32 modulator
    (fun (ms,cs) => AmRadio.Spec.amModulate 2 0.5 ms cs)
    (fun (_,cs) => cs.length) (fun (ms,cs) out => (ms.toArray,cs.toArray,out)) .ok
    #[([],[]), ([],[1]), ([1],[]), ([0,1],[-1,1,-1,1]), ([1,2],[0.5]), ([0],[1,2,3])])
  let rect ← NativeCall.compileProc dir runner "am_demodulate"
    (AmRadio.Kernel.demodulateProc C 2)
  checked := checked + (← checkBuffer runner cfg "am_demodulate" .f32 rect
    (AmRadio.Spec.demodulate 2) List.length args .ok signals)
  let mono ← NativeCall.compileProc dir runner "fm_mono" (StreamItFm.Kernel.monauralizeProc C)
  checked := checked + (← checkBuffer runner cfg "fm_mono" .f32 mono
    StreamItFm.Spec.monauralize List.length planes .ok channels)
  let fm ← NativeCall.compileProc dir runner "fm_demod"
    (StreamItFm.Kernel.fmDemodulatorProc C math 2)
  checked := checked + (← checkBuffer runner cfg "fm_demod" .f32 fm
    (StreamItFm.Spec.fmDemodulator 2) List.length args .ok signals)
  let quad ← NativeCall.compileProc dir runner "fm_quadrature"
    (GnuRadioFm.Kernel.demodQuadFmProc C math 1.5)
  checked := checked + (← checkBuffer runner cfg "fm_quadrature" .f32 quad
    (GnuRadioFm.Spec.demodQuadFm Float32.atan2 1.5) List.length planes .ok channels)
  let filters : List (Array Float32 × Nat) := [(#[2,1],1), (#[0.25,-1,0.5],0), (#[],0), (#[1],0)]
  for (ws,d) in filters do
    let name := s!"fir_{ws.size}_{d}"
    let fir ← NativeCall.compileProc dir runner name (StreamItFm.Kernel.firFilterProc C ws d)
    checked := checked + (← checkBuffer runner cfg name .f32 fir
      (fun xs => (StreamItFm.Spec.firFilter ws xs.toArray d).toList) List.length args .ok signals)
  return checked

def check (dir : System.FilePath) (runner : NativeCall.Runner) (config : Configuration) : IO Nat := do
  let runs ← codec dir runner config
  let amFm ← radio dir runner config
  let sliding ← windows dir runner config
  return runs + amFm + sliding

end LeanGenTests.Outputs
