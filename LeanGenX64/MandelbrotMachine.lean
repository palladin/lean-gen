import LeanGenX64.Mandelbrot
import LeanGenX64.LayoutPreservation

/-! Place both frame kernels in the same checked x86-64 image. The single
extra scalar step executes the very Lean function exported to the native
linker. No assumption about its returned value is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192

namespace LeanGen.Examples.Mandelbrot.X86

open LeanGen.X64 X64.Preservation
open Kraken.X64.SysV Std.ExtHashMap

def helper : ScalarHelper :=
  ⟨Optimized.symbol, fun r => Numeric.words r.rdi r.rsi r.rdx r.rcx r.r8 r.r9⟩

private theorem decodeFloat (x : UInt64) : Runtime.decode .f64 x = Float.ofBits x := by
  change Float.ofBits x.toNat.toUInt64 = _
  rw [Nat.toUInt64, UInt64.ofNat_toNat]

private theorem decodeWord (x : UInt64) : Runtime.decode .u64 x = x := by
  rw [Runtime.decode, ← Cde.Scalar.toBits_u64, Cde.Scalar.ofBits_toBits]

private theorem call {p : Program} (h : CodeLayout.Checked p) {i : Nat}
    (entry : p[i]? = some (.label Optimized.symbol)) (word : p[i+1]? = some boundaryWord) :
    Requires (h.extended helper) 8 := by
  let m := h.extended helper
  have fits := (List.getElem?_eq_some_iff.mp entry).1
  have label : m.program[i]? = some (.label Optimized.symbol) := by
    change (p ++ boundaries)[i]? = _
    rwa [List.getElem?_append_left fits]
  refine ⟨i,label,by decide,?_⟩
  rintro ⟨phase,x,y,dx,dy,j⟩ d t u ra P arity frame input initial
  have a : Runtime.decode .f64 d.regs.rdi = phase := input.1.2
  have b : Runtime.decode .f64 d.regs.rsi = x := input.2.1.2
  have c : Runtime.decode .f64 d.regs.rdx = y := input.2.2.1.2
  have e : Runtime.decode .f64 d.regs.rcx = dx := input.2.2.2.1.2
  have f : Runtime.decode .f64 d.regs.r8 = dy := input.2.2.2.2.1.2
  have g : Runtime.decode .u64 d.regs.r9 = j := input.2.2.2.2.2.1.2
  change Kraken.X64.SysV.Call 0 P ra d at initial
  change Eventually m.step (fun q =>
    q.pc = ra ∧ Ret 0 P ra d q.data ∧ Admissible (.scalar .u64) q.data.regs.rax ∧
    Runtime.decode .u64 q.data.regs.rax = Numeric.sample phase x y dx dy j) (m.atPC i d)
  obtain ⟨align,df,mem⟩ := initial
  refine Eventually.step _ _ (.inr ⟨h.guarded helper entry word,Image.resolve label,align,?_⟩)
    (fun _ hit => .done _ hit)
  have read := Mem.loadInt_sep _ _ Width.W64.bytes _ _ mem (Int.toBytes_length _ _) (by decide)
  simp only [helperReturn,Instr.interp,Operation.interp,Reg64s.get64,MachineData.load,read,
    Kraken.Effects.All_require_read_access,Kraken.Effects.All]
  refine ⟨?_,⟨rfl,df,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,?_⟩,
    ⟨by decide, UInt64.toNat_lt_size _⟩,?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · exact Kraken.Stack.Owned.intro mem (Int.toBytes_length _ _)
  · rw [decodeWord, ← a, ← b, ← c, ← e, ← f, ← g, decodeWord]
    simp only [decodeFloat]
    rfl

variable {pair : Function × Function}

def code (pair : Function × Function) : Program :=
  lower (pair.1.code ++ pair.2.code).toArray ++ [.label Optimized.symbol, boundaryWord]

def image (h : CodeLayout.Checked (code pair)) : Image := h.extended helper

def Executes (m : Image) (i : Nat) (name : String) (meaning : Meaning) : Prop :=
  m.program[i]? = some (.label name) ∧ ∃ bytes : Nat, bytes ≤ 32824 ∧ bytes % 16 = 8 ∧
    Runs m i bytes meaning

/-- Both expanded Kraken segments implement the same Cde behavior at their
actual offsets, including the checked call and return of the scalar helper. -/
theorem native_eq_reference (ok : Viewer.entries generator = .ok pair)
    (h : CodeLayout.Checked (code pair)) :
    let m := image h
    let eval := Reference.eval (Reference.reference generator)
    Executes m 0 "mandelbrot_native" eval ∧
    Executes m (segment pair.1.code 0).length "mandelbrot_frame" eval := by
  unfold Viewer.entries at ok
  obtain ⟨fast,a,b⟩ := CdeTop.exists_of_bind_eq_ok ok
  obtain ⟨ref,original,res⟩ := CdeTop.exists_of_bind_eq_ok b
  obtain rfl : (fast,ref) = pair := Except.ok.inj res
  obtain ⟨slow,quick⟩ := refines_reference (ref := ref) original a
  let m := image h
  let tail : Program := [.label Optimized.symbol,boundaryWord] ++ boundaries
  have link : m.program = segment fast.code 0 ++ segment ref.code fast.code.length ++ tail := by
    change code (fast,ref) ++ boundaries = _
    have expand : lower (fast.code ++ ref.code).toArray = segment (fast.code ++ ref.code) 0 := by
      simp [lower,segment]
    simp only [code,expand,segment_append,tail,List.append_assoc,Nat.add_zero]
  have dep : Requires m 8 := by
    apply call h (i := (lower (fast.code ++ ref.code).toArray).length)
    · simp [code]
    · rw [code, List.getElem?_append_right (by simp), Nat.add_sub_cancel_left]
      rfl
  have rt : RuntimeLinked m 8 := h.extended_runtime helper
  obtain ⟨x,bx,ax,fx⟩ := quick
  obtain ⟨y,by',ay,fy⟩ := slow
  obtain ⟨la,ra⟩ := fx m 0 0 (segment ref.code fast.code.length ++ tail)
    (by rw [List.drop_zero,link,List.append_assoc])
  obtain ⟨lb,rb⟩ := fy m (segment fast.code 0).length fast.code.length tail
    (by rw [link,List.append_assoc,List.drop_left])
  refine ⟨⟨la,x+8,by omega,by omega,ra 8 (x+8) rt (by omega) (by omega) ?_⟩,
    ⟨lb,y+8,by omega,by omega,rb 8 (y+8) rt (by omega) (by omega) trivial⟩⟩
  rw [Nat.add_sub_cancel_left]
  exact dep

end LeanGen.Examples.Mandelbrot.X86
