import LeanGen.Examples.Mandelbrot.Viewer.Compile
import LeanGen.Examples.Mandelbrot.Proofs.AArch64
import LeanGen.Kraken.LayoutPreservation

/-! Place both frame kernels in the same checked AArch64 image. The single
extra scalar step executes the very Lean function exported to the native
linker. No assumption about its returned value is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192

namespace LeanGen.Examples.Mandelbrot.Viewer

open LeanGen.AArch64 AArch64.Preservation
open Kraken.AArch64.AAPCS64

def helper : ScalarHelper :=
  ⟨Optimized.symbol, fun r => Numeric.words r.X0 r.X1 r.X2 r.X3 r.X4 r.X5⟩

private theorem decodeFloat (x : UInt64) : Runtime.decode .f64 x = Float.ofBits x := by
  change Float.ofBits x.toNat.toUInt64 = _
  rw [Nat.toUInt64, UInt64.ofNat_toNat]

private theorem decodeWord (x : UInt64) : Runtime.decode .u64 x = x := by
  rw [Runtime.decode, ← Cde.Scalar.toBits_u64, Cde.Scalar.ofBits_toBits]

private theorem call {p : Program} (h : CodeLayout.Checked p) {i : Nat}
    (entry : p[i]? = some (.label Optimized.symbol)) (word : p[i+1]? = some boundaryWord) :
    Optimized.Requires (h.extended helper) 0 := by
  let m := h.extended helper
  have fits := (List.getElem?_eq_some_iff.mp entry).1
  have label : m.program[i]? = some (.label Optimized.symbol) := by
    change (p ++ runtimeStubs)[i]? = _
    rwa [List.getElem?_append_left fits]
  refine ⟨i,label,?_⟩
  rintro ⟨phase,x,y,dx,dy,j⟩ d ra P input initial
  have a : Runtime.decode .f64 d.regs.X0 = phase := input.1.2
  have b : Runtime.decode .f64 d.regs.X1 = x := input.2.1.2
  have c : Runtime.decode .f64 d.regs.X2 = y := input.2.2.1.2
  have e : Runtime.decode .f64 d.regs.X3 = dx := input.2.2.2.1.2
  have f : Runtime.decode .f64 d.regs.X4 = dy := input.2.2.2.2.1.2
  have g : Runtime.decode .u64 d.regs.X5 = j := input.2.2.2.2.2.1.2
  change Eventually m.step (fun q =>
    q.pc = ra ∧ Ret 0 P ra d q.data ∧ Admissible (.scalar .u64) q.data.regs.X0 ∧
    Runtime.decode .u64 q.data.regs.X0 = Numeric.sample phase x y dx dy j) (m.atPC i d)
  refine Eventually.step _ (Eq (helper.resume d))
    (.inr ⟨h.guarded helper entry word, Image.resolve label, rfl⟩) ?_
  rintro _ rfl
  refine .done _ ⟨Int64.toBitVec_inj.mp initial.2.1,
    ⟨rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,initial.2.2⟩,
    ⟨by decide,UInt64.toNat_lt_size _⟩,?_⟩
  rw [decodeWord, ← a, ← b, ← c, ← e, ← f, ← g, decodeWord]
  simp only [decodeFloat]
  rfl

variable {pair : Function × Function}

private theorem compiled (ok : compile .aarch64 = .ok pair) :
    CodeLayout.Checked (code pair) ∧
    Optimized.compile generator "mandelbrot_native" = .ok pair.1 ∧
    Reference.compile "mandelbrot_frame" = .ok pair.2 := by
  rw [compile] at ok
  obtain ⟨v,built,out⟩ := CdeTop.exists_of_bind_eq_ok ok
  obtain ⟨rfl,layout⟩ := CodeLayout.verify_ok.mp out
  unfold entries at built
  obtain ⟨fast,a,b⟩ := CdeTop.exists_of_bind_eq_ok built
  obtain ⟨ref,original,res⟩ := CdeTop.exists_of_bind_eq_ok b
  obtain rfl : (fast,ref) = v := Except.ok.inj res
  exact ⟨layout,a,original⟩

def image (ok : compile .aarch64 = .ok pair) : Image :=
  (compiled ok).1.extended helper

def Executes (m : Image) (i : Nat) (name : String) (meaning : Reference.Meaning) : Prop :=
  m.program[i]? = some (.label name) ∧ ∃ bytes : Nat, bytes ≤ 32784 ∧ bytes % 16 = 0 ∧
    Reference.Runs m i bytes 0 meaning

/-- Both entry points in the checked viewer image agree on all calls to
the Cde frame. Their stack sizes may differ. The result includes every byte
of the returned pixel array, the count and checked bounds failures. -/
theorem native_eq_reference (ok : compile .aarch64 = .ok pair) :
    let m := image ok
    let eval := Reference.eval (Reference.reference generator)
    Executes m 0 "mandelbrot_native" eval ∧
    Executes m pair.1.code.length "mandelbrot_frame" eval := by
  have h := (compiled ok).1
  obtain ⟨ref,fast⟩ := Optimized.refines_reference (compiled ok).2.2 (compiled ok).2.1
  let m := image ok
  let tail : Program := [.label Optimized.symbol,boundaryWord] ++ runtimeStubs
  have link : m.program = pair.1.code ++ pair.2.code ++ tail := by
    change code pair ++ runtimeStubs = _
    simp only [code,tail,List.append_assoc]
  have dep : Optimized.Requires m 0 := by
    apply call h (i := (pair.1.code ++ pair.2.code).length)
    · simp [code]
    · rw [code, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      rfl
  have rt : RuntimeLinked m 0 := h.extended_runtime helper
  obtain ⟨a,ba,aa,fa⟩ := fast
  obtain ⟨b,bb,ab,fb⟩ := ref
  obtain ⟨la,ra⟩ := fa m 0 (pair.2.code ++ tail) (by rw [List.drop_zero,link,List.append_assoc])
  obtain ⟨lb,rb⟩ := fb m pair.1.code.length tail (by rw [link,List.append_assoc,List.drop_left])
  exact ⟨⟨la,a,ba,aa,ra 0 rt dep⟩,⟨lb,b,bb,ab,rb 0 rt trivial⟩⟩

end LeanGen.Examples.Mandelbrot.Viewer
