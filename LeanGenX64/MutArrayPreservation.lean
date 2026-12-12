import LeanGenX64.Preservation.InPlace

/-! Correctness of writable array procedures in Kraken's System V semantics. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

namespace LeanGen.X64
open Kraken.X64.SysV Std.ExtHashMap
open CdeTop (MutArrayKernel)
open Preservation

variable {k r : Cde.Scalar} {name : String} {program : Program}

private theorem separate (v : Invocation) (n : v.n = 2) (P Q : DataMem → Prop) :
    (v.activation (Q ⋆ P)).caller = Q ⋆ (v.activation P).caller := by
  simp only [Invocation.activation,Invocation.saved,n,Frame.Arguments,show ¬ 8 ≤ 2 by decide,
    show ¬ 7 ≤ 2 by decide,↓reduceIte,Frame.Saved]
  simp only [← sep_assoc]
  rw [sep_assoc _ Q P,sep_comm_l]
  simp only [← sep_assoc]

private theorem frozen_eq (v : Invocation) (n : v.n = 2) (P : DataMem → Prop)
    (b : Borrow) (w : Words) :
    v.activation (b.attach w P) = Writable.frozen (v.activation P b) w := by
  have eq : (v.activation (b.attach w P)).caller = b.attach w (v.activation P).caller := by
    rw [Borrow.separate,Borrow.separate,separate v n]
  change {v.activation P with caller := (v.activation (b.attach w P)).caller} =
    {v.activation P with caller := b.attach w (v.activation P).caller}
  rw [eq]

/-- The caller lends one buffer. The reservation counts the return address. -/
def RunsMutArray (k r : Cde.Scalar) (m : Image) (i total : Nat)
    (source : Array k.denote → Except Semantics.Fault (r.denote × Array k.denote)) : Prop :=
  ∀ (xs : Array k.denote) (initial : MachineData) (ra : Int64) (rest : DataMem → Prop),
    let addr := initial.regs.rsi.toBitVec
    initial.regs.rdi.toNat = xs.size → xs.size * (k.width/8) ≤ 2^64 →
    Kraken.X64.SysV.Call (total-8) (Eq ((packed k xs).At addr) ⋆ rest) ra initial →
    Observes m (source xs) (fun y q =>
      ∃ bs : List UInt8, bs.length = xs.size * (k.width/8) ∧ representsArray k y.2 bs ∧
        q.pc = ra ∧ Ret (total-8) (Eq (bs.At addr) ⋆ rest) ra initial q.data ∧
        Runtime.decode r q.data.regs.rax = y.1) (m.atPC i initial)

/-- The length and pointer are passed in rdi and rsi. On a successful call,
the returned scalar and every element in the same buffer decode to their
source values. Other caller memory is preserved. -/
def MutArrayAgrees (k r : Cde.Scalar) (name : String) (program : Program)
    (source : Array k.denote → Except Semantics.Fault (r.denote × Array k.denote)) : Prop :=
  ∃ need : Nat, need ≤ 32816 ∧ need % 16 = 0 ∧
    ∀ (m : Image) (i : Nat) (tail : Program), m.program.drop i = program ++ tail →
    m.program[i]? = some (.label name) ∧
    ∀ extra total : Nat, RuntimeLinked m extra → need + extra ≤ total → total ≤ 2^64 →
      RunsMutArray k r m i total source

theorem compileMutArray_correct (p : MutArrayKernel k r)
    (compiled : X64Cde.mutArrayProgram name p = .ok program) :
    MutArrayAgrees k r name program (Semantics.runMutArray p) := by
  obtain ⟨slot,mid,final,act,last,rfl⟩ := Writable.extract compiled
  obtain ⟨step,_,bound⟩ := Writable.limits act last
  have params : final.params.size = 2 := by rw [((step.trans (Forward.load _ _ last)).params)]; rfl
  refine ⟨Frame.frameBytes final + 48, by unfold Frame.frameBytes; omega,
    by unfold Frame.frameBytes; omega, ?_⟩
  intro m i tail linked
  unfold Frame.standalone at linked
  rw [params] at linked
  refine ⟨Frame.head (tail := _ ++ tail) linked, ?_⟩
  intro extra total rt budget fit xs initial ra rest addr len fits call
  let b : Borrow := ⟨initial.regs.rsi, xs.size * (k.width/8), fits⟩
  let w := fillBuffer (packed k xs)
  have size : (packed k xs).length = b.size := (packed_represents k xs).1
  have data : packet w bufferStart b.size = packed k xs := by
    rw [← size]
    exact fillBuffer_bytes _
  have mem : b.attach w rest = Eq ((packed k xs).At addr) ⋆ rest := by
    rw [Borrow.separate, Borrow.part, ← data]
  rw [← mem] at call
  let remain := total - (Frame.frameBytes final + 48)
  have num : Frame.frameBytes final + remain + 40 = total - 8 := by unfold remain; omega
  let v : Invocation := ⟨initial,ra,2,0,0,final,bound,remain,call.1,by omega⟩
  have depth : v.depth = total - 8 := num
  rw [← depth] at call
  let c := v.activation rest b
  have link : v.located m name i 0 tail := linked
  have start := Invocation.prologue (P := b.attach w rest) link call
  rw [frozen_eq v rfl] at start
  refine Observes.before start ?_
  intro q hq
  apply At.cases hq
  intro d hd
  have runtime := rt.grow (total := remain) (by unfold remain; omega) (by unfold remain; omega)
  have run := Writable.execute (c := c) (initialWords := w) (rest := v.saved rest)
    act last (Invocation.loaded link) runtime rfl ⟨len,rfl,rfl,data⟩ hd
  refine run.after ?_
  intro result z hz
  apply At.cases hz
  rintro u ⟨bs,length,repr,inside,decode,store⟩
  let P := Eq (bs.At addr) ⋆ rest
  have done : u.dmem =⋆ Kraken.Stack.Owned v.bytes v.sp ⋆ (v.activation P).caller := by
    unfold P
    rw [separate v rfl]
    exact store
  apply m.lift
  refine Invocation.epilogue link inside.2.2.1 inside.2.2.2.1 inside.2.2.2.2 done ?_
  intro out restored eq
  rw [depth] at restored
  exact ⟨bs,length,repr,rfl,restored,by rw [eq]; exact decode⟩

/-- Transfer a specification of both the scalar return and final contents
to the instructions that update the caller's buffer. -/
theorem compileMutArray_spec (p : MutArrayKernel k r)
    (spec : Array k.denote → r.denote × Array k.denote)
    (compiled : X64Cde.mutArrayProgram name p = .ok program)
    (correct : ∀ xs, Semantics.runMutArray p xs = .ok (spec xs)) :
    MutArrayAgrees k r name program (fun xs => .ok (spec xs)) := by
  rw [← funext correct]
  exact compileMutArray_correct p compiled

end LeanGen.X64
