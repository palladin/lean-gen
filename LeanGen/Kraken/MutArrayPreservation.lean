import LeanGen.Kraken.Preservation.InPlace

/-! Compiler correctness for an arbitrary procedure borrowing writable storage. -/

set_option autoImplicit false
namespace LeanGen.AArch64
open Kraken.AArch64.AAPCS64 Std.ExtHashMap
open CdeTop (MutArrayKernel)
open Preservation (Image RuntimeLinked Observes representsArray outside)

variable {k r : Cde.Scalar} {name : String} {f : Function}

/-- Agreement for a borrowed buffer at instruction index `i` of one image. -/
def RunsMutArray (k r : Cde.Scalar) (m : Image) (i bytes extra : Nat)
    (source : Array k.denote → Except Semantics.Fault (r.denote × Array k.denote)) : Prop :=
  ∀ (xs : Array k.denote) (initial : MachineData) (ra : Int64) (rest : DataMem),
    let addr := initial.regs.X1.toBitVec
    let saved := outside initial bytes extra rest []
    initial.regs.X0.toNat = xs.size → xs.size * (k.width/8) ≤ 2^64 →
    Call bytes (Eq ((Preservation.packed k xs).At addr) ⋆ saved) ra initial →
    Observes m (source xs) (fun y q =>
      ∃ bs : List UInt8, bs.length = xs.size * (k.width/8) ∧ representsArray k y.2 bs ∧
        q.pc = ra ∧ Ret bytes (Eq (bs.At addr) ⋆ saved) ra initial q.data ∧
        Runtime.decode r q.data.regs.X0 = y.1) (m.atPC i initial)

/-- The length and pointer are passed in X0 and X1. On a successful call,
the returned scalar and every element in the same buffer must decode to
their source values. All other caller memory is preserved. -/
def MutArrayAgrees (k r : Cde.Scalar) (name : String) (f : Function)
    (source : Array k.denote → Except Semantics.Fault (r.denote × Array k.denote)) : Prop :=
  ∃ bytes : Nat, bytes ≤ 32784 ∧ bytes % 16 = 0 ∧
    ∀ (m : Image) (i : Nat) (tail : Program), m.program.drop i = f.code ++ tail →
    m.program[i]? = some (.label name) ∧
    ∀ (extra : Nat), RuntimeLinked m extra →
      RunsMutArray k r m i bytes extra source

/-- Compilation preserves the result, writes, checked faults and divergence
of every kernel built with the writable-array interface. -/
theorem compileMutArray_correct (p : MutArrayKernel k r)
    (compiled : AArch64Cde.compileMutArray name p = .ok f) :
    MutArrayAgrees k r name f (Semantics.runMutArray p) := by
  obtain ⟨v,mid,final,act,last,rfl⟩ := Preservation.Writable.extract compiled
  obtain ⟨_,_,bound⟩ := Preservation.Writable.limits act last
  refine ⟨Build.frameBytes final + 16, by unfold Build.frameBytes; omega,
    by unfold Build.frameBytes; omega, ?_⟩
  intro m i tail linked
  refine ⟨Preservation.at_head linked, ?_⟩
  intro extra rt xs initial ra rest addr saved len fits call
  let b : Borrow := ⟨initial.regs.X1, xs.size * (k.width/8), fits⟩
  let w := Preservation.fillBuffer (Preservation.packed k xs)
  have size : (Preservation.packed k xs).length = b.size := (Preservation.packed_represents k xs).1
  have data : Preservation.packet w bufferStart b.size = Preservation.packed k xs := by
    rw [← size]
    exact Preservation.fillBuffer_bytes _
  have mem : b.attach w saved = Eq ((Preservation.packed k xs).At addr) ⋆ saved := by
    rw [Borrow.separate, Borrow.part, ← data]
  rw [← mem] at call
  let c : Preservation.Activation := ⟨saved,ra,initial,final,bound,i,b,w,call⟩
  exact Preservation.Writable.execute (c := c) (tail := tail) (rest := rest) act last linked rt
    rfl ⟨len,rfl,rfl,data⟩

/-- Transfer a specification of both the scalar return and final contents
to the instructions that update the caller's buffer. -/
theorem compileMutArray_spec (p : MutArrayKernel k r)
    (spec : Array k.denote → r.denote × Array k.denote)
    (compiled : AArch64Cde.compileMutArray name p = .ok f)
    (correct : ∀ xs, Semantics.runMutArray p xs = .ok (spec xs)) :
    MutArrayAgrees k r name f (fun xs => .ok (spec xs)) := by
  rw [← funext correct]
  exact compileMutArray_correct p compiled

end LeanGen.AArch64
