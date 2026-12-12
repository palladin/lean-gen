import LeanGen.Kraken.Preservation.Writable

/-! Running a writable kernel from its entry label to a return with both
the decoded result and the contents of the borrowed storage. -/

set_option autoImplicit false
namespace LeanGen.AArch64.Preservation.Writable
open Cde (Ty Dim Region)
open CdeTop (MutArrayKernel)
open AArch64Cde (statementAction operand)
open Kraken.AArch64.AAPCS64 Std.ExtHashMap

variable {k r : Cde.Scalar} {name : String} {env : Dim.Env}
    {p : MutArrayKernel k r} {xs : Array k.denote} {m : Image}
    {c : Activation} {extra : Nat} {rest : DataMem}

def world (c : Activation) (name : String) (rt : RuntimeLinked m extra)
    (out : c.caller = outside c.initial (Build.frameBytes c.final + 16) extra rest []) : World :=
  ⟨m,c.origin name,c,extra,Eq rest,rt,by rw [out, outside, c.offset]; rfl,fun _ => bufferStart,fun i => 8192 ≤ i,1⟩

theorem scope (rt : RuntimeLinked m extra)
    (out : c.caller = outside c.initial (Build.frameBytes c.final + 16) extra rest []) :
    Scope (world c name rt out) (vars env k) (beginBody name) := by
  apply Scope.bind (v := .stack 8)
  · refine ⟨by rfl',fun h => Or.inr h,fun h => False.elim h,?_,fun h => False.elim h⟩
    intro i v h
    change #[LeanGen.Native.Slot.stack 0][i]? = some v at h
    cases i with
    | zero => obtain rfl : v = .stack 0 := (Option.some.inj h).symm; exact (by decide : 0 < 16)
    | succ i => rw [Array.getElem?_eq_none (by simp)] at h; contradiction
  · exact (by decide : 8 < 16)

structure Inputs (c : Activation) (k : Cde.Scalar) (xs : Array k.denote) : Prop where
  length : c.initial.regs.X0.toNat = xs.size
  ptr : c.initial.regs.X1 = c.borrow.ptr
  size : c.borrow.size = xs.size * (k.width/8)
  data : packet c.input bufferStart c.borrow.size = packed k xs

theorem initial {d : MachineData} (rt : RuntimeLinked m extra)
    (out : c.caller = outside c.initial (Build.frameBytes c.final + 16) extra rest [])
    (input : Inputs c k xs) (fits : 16 ≤ c.final.size) (h : (frozen c).filled 2 d) :
    Invariant (world c name rt out) (vars (sizes xs.size) k) (beginBody name).dimensions
      (region k) (xs.toVector, ()) d := by
  let g := world c name rt out
  let env := sizes xs.size
  obtain ⟨w, hw, regs, len, ptr, high⟩ := thaw h
  have inside : c.inside d := by
    refine ⟨⟨w,hw⟩, regs ▸ rfl, ?_⟩
    simp only [SavedRegs, regs, and_self]
  have addr : Raw env g (.ptr (cell k) (region k)) .fst (w 1) := by
    refine ⟨inferInstance,Nat.le_refl _,.here,rfl,?_⟩
    intro slots same
    have eq : slots 0 = bufferStart := same 0 (Nat.lt_succ_self 0)
    simp only [LocationPath.address,depth,eq,Nat.zero_mul, show Nat.toUInt64 0 = 0 by rfl,
      UInt64.add_zero, Activation.address, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self]
    exact ptr.trans input.ptr
  have room : 2 ≤ c.capacity := by have := c.space; omega
  have bs : Bindings g (empty env) w :=
    ⟨fun h => False.elim h, fun h => False.elim h⟩
  refine ⟨inside, w, hw, bs.bind (v := .stack 8) (by exact (by decide : ¬8192 ≤ 1))
    (.slot (i := 1) (by exact room)) addr, ?_, ?_⟩
  · intro i v found
    change #[LeanGen.Native.Slot.stack 0][i]? = some v at found
    cases i with
    | zero =>
      obtain rfl : v = .stack 0 := (Option.some.inj found).symm
      exact ⟨by exact (by decide : ¬8192 ≤ 0),w 0,.slot (i := 0) (by change 0 < c.capacity; omega),
        (congrArg UInt64.toNat len).trans input.length⟩
    | succ i => rw [Array.getElem?_eq_none (by simp)] at found; contradiction
  · have size : extent env (cell k) = c.borrow.size := by
      rw [input.size]
      simp only [extent,cellCount,leafType,nativeType,LeanGen.Native.NativeType.bytes, Nat.mul_one]
      rfl
    refine ⟨trivial,?_,Nat.zero_le _,by exact (by decide : bufferStart % 8 = 0),.inr ⟨Nat.le_refl _,?_⟩,?_,inferInstance,
      inferInstance,Or.inr (Nat.le_refl _)⟩
    · apply (array_storage (env := env) (g := g) (k := k) (dim := .param 0)
        (ys := xs.toVector) input.size).mpr
      have eq : packet w bufferStart c.borrow.size = packet c.input bufferStart c.borrow.size := by
        unfold packet Words.bytes
        congr 1
        funext i
        simp only [high _ (by unfold bufferStart; omega : 8192 ≤ (bufferStart+i.val)/8)]
      rw [eq,input.data]
      exact packed_represents ..
    · change bufferStart + extent env (cell k) ≤ bufferStart + c.borrow.size
      rw [size]
      exact Nat.le_refl _
    · intro i _
      change 8192 ≤ (bufferStart+i)/8
      unfold bufferStart
      omega

def output (c : Activation) (k r : Cde.Scalar) (y : r.denote × Array k.denote)
    (q : MachineState) : Prop :=
  ∃ bs : List UInt8, bs.length = c.borrow.size ∧ representsArray k y.2 bs ∧
    c.withMemory (Eq (bs.At c.borrow.ptr.toBitVec) ⋆ c.caller) (k := r) y.1 q

theorem execute {tail : Program} {mid : BuildState} {v : Slot}
    (act : (statementAction (target p)).run (beginBody name) = .ok (some v,mid))
    (last : (Build.load .X0 v).run mid = .ok ((),c.final))
    (link : c.linked m name r tail) (rt : RuntimeLinked m extra)
    (out : c.caller = outside c.initial (Build.frameBytes c.final + 16) extra rest [])
    (input : Inputs c k xs) :
    Observes m (Semantics.runMutArray p xs) (output c k r) (m.atPC c.index c.initial) := by
  let env := sizes xs.size
  let g := world c name rt out
  obtain ⟨e, fits, _⟩ := limits act last
  have final := c.loaded link
  have pl := final.before (Forward.load _ _ last)
  have run := (statement_sound (derived (env := env) p)).run (scope rt out) act
    ⟨pl,(Forward.load _ _ last).size⟩ rfl (xs.toVector,())
  refine Observes.before (begin_call link fits (pl.before e)) ?_
  intro q hq
  have exec := run.post (q := q) ⟨hq.1,initial rt out input fits hq.2⟩
  change Observes m (((source env p) (xs.toVector,())).map fun y => (y.1,y.2.1.toArray)) _ _
  cases eq : (source env p) (xs.toVector,()) with
  | error fault =>
    rw [eq] at exec
    cases fault <;> exact exec
  | ok y =>
    rw [eq] at exec
    refine eventually_trans _ _ _ _ exec ?_
    intro z hz
    apply At.cases hz
    rintro data ⟨w,state,_,_,_,raw,read,_,decoded⟩
    have array : Stored env g w (cell k) y.2.1 bufferStart := state.2.2.2.2.2.1
    have repr := (array_storage (k := k) (dim := .param 0) (ys := y.2.1) input.size).mp array
    obtain ⟨⟨_,sp,saved⟩,⟨mem,fp,lr⟩,_⟩ := state
    apply m.prefix
    apply load_exec (r := data.regs) (flags := data.status) last final sp read _ data.dmem mem
    intro mem' held
    apply Eventually.done
    have done := c.epilogue link (w := w) (x := y.1)
      (d := ⟨{data.regs with X0 := raw}, data.status,mem'⟩)
      ⟨held,fp,lr⟩ ⟨⟨_,held,fp,lr⟩,sp,saved⟩ decoded
    rw [Borrow.separate] at done
    exact eventually_weaken _ _ _ _ (fun z hz => ⟨_,packet_length,repr,hz⟩) done

end LeanGen.AArch64.Preservation.Writable
