import LeanGen.Examples.Mandelbrot.Correctness
import LeanGen.Kraken.MutArrayPreservation

/-! AArch64 call contracts for the reference and optimized frames. The first register
holds the phase, followed by the length and pointer of a writable array. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 540000

namespace LeanGen.Examples.Mandelbrot.Reference
open LeanGen.AArch64 AArch64.Preservation AArch64.Preservation.Writable
open Cde (Region Dim)
open AArch64Cde (kernelOperations operand statementAction resultAction)
open Kraken.AArch64.AAPCS64 Std.ExtHashMap

variable {env : Dim.Env} {name : String} {f : Function} {xs : Array UInt32}

def Linked (p : Model generator) (m : Image) (extra : Nat) : Prop :=
  ∀ {env ps k a b}, p.symbols env ps k a b →
    (∀ i, CdeTop.Param.array i ∉ ps) ∧
    Callee m extra (AArch64Cde.callee b).name ps k (Semantics.applyInputs ps a)

variable {p : Model generator}

def first (name : String) := spill {name} (.scalar .f64) .X0
def second (name : String) := spill (first name) .size .X1
def third (name : String) := spill (second name) .ptr .X2
def beginBody (name : String) := {third name with dimensions := #[.stack 8]}

def compile (name : String) :=
  AArch64Cde.compileProc name (Kernel.frameProc AArch64Cde.top)

theorem enter_body (body : {s : Region} → {cap : Dim} →
    kernelOperations.Exp s .f64 → kernelOperations.Local s (.array cap .u32) →
      kernelOperations.Stm s .u64) (name : String) :
    (generator.target.argBase "phase" fun phase =>
      generator.target.argArray .write "pixels" fun out =>
        body (generator.target.weaken phase) out :
          generator.target.Proc [.base .f64] .u64 (some .u32)).run.run {name} =
      (resultAction (body (s := σ) (cap := .param 0)
        (operand (.stack 0)) (.here (operand (.stack 16))))).run (beginBody name) := by rfl'

def Emitted (p : Model generator) (name : String) (f : Function) :=
    ∃ v mid final, (statementAction p.target).run (beginBody name) = .ok (some v,mid) ∧
      (Build.load .X0 v).run mid = .ok ((),final) ∧ f = Build.finish name (.scalar .u64) final

theorem emitted {v : Slot} {mid final : BuildState}
    (raw : (resultAction p.target).run (beginBody name) = .ok (v,mid))
    (last : (Build.load .X0 v).run mid = .ok ((),final)) :
    Emitted p name (Build.finish name (.scalar .u64) final) := by
  unfold resultAction AArch64Cde.result Native.Generator.result at raw
  obtain ⟨val,t,act,done⟩ := Build.bind_ok raw
  cases val with
  | none => contradiction
  | some a =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj done)
    exact ⟨a,t,final,act,last,rfl⟩

theorem extract (ok : compile name = .ok f) : Emitted (reference generator) name f := by
  unfold compile AArch64Cde.compileProc Native.Generator.compileProc at ok
  obtain ⟨_, _, emit⟩ := CdeTop.exists_of_bind_eq_ok ok
  obtain ⟨_, built, out⟩ := CdeTop.exists_of_bind_eq_ok emit
  rw [project] at built
  change Module.verify (fun fn => #[fn]) _ = .ok f at out
  obtain ⟨rfl, _⟩ := Module.verify_ok.mp out
  obtain ⟨v,mid,final,run,last,rfl⟩ := Build.function_ok built
  apply emitted (mid := mid) _ last
  refine (enter_body (Kernel.frame kernelOperations) name).symm.trans ?_
  exact run

variable {m : Image} {c : Activation} {extra : Nat} {rest : DataMem}

theorem first_param (name : String) :
    (Build.parameter (.scalar .f64)).run {name} = .ok (.stack 0,first name) := by rfl'
theorem second_param (name : String) :
    (Build.parameter .size).run (first name) = .ok (.stack 8,second name) := by rfl'
theorem third_param (name : String) :
    (Build.parameter .ptr).run (second name) = .ok (.stack 16,third name) := by rfl'

theorem limits (der : Derived p) {v : Slot} {mid final : BuildState}
    (act : (statementAction p.target).run (beginBody name) = .ok (some v,mid))
    (last : (Build.load .X0 v).run mid = .ok ((),final)) :
    Extends (beginBody name) mid ∧ 24 ≤ final.size ∧ final.size ≤ 32768 := by
  have ctx : (vars p (fun _ => 0) 0).Assumptions (Forward.stable _) :=
    CdeTop.Operations.Relation.Assumptions.bind
      (CdeTop.Operations.Relation.Assumptions.bind (R := imports p _)
        ⟨fun h => False.elim h, fun _ => trivial⟩ (Forward.pure _)) (Forward.pure _)
  have e := (der 0).interpret Forward.laws ctx act
  have all := e.trans (Forward.load _ _ last)
  have b := all.space
  have a : (beginBody name).size = 24 := rfl
  exact ⟨e, all.size, by omega⟩

theorem thaw {c : Activation} {d : MachineData} (h : (frozen c).filled 3 d) :
    ∃ w, c.storage w d ∧ d.regs = c.regs ∧ w 0 = c.initial.regs.X0 ∧ w 1 = c.initial.regs.X1 ∧ w 2 = c.initial.regs.X2 ∧
      ∀ i, 8192 ≤ i → w i = c.input i := by
  obtain ⟨⟨w,⟨hw,fp,lr⟩,args⟩,regs,_⟩ := h
  let v : Words := fun i => if 8192 ≤ i then c.input i else w i
  have high (i : Nat) (hi : 8192 ≤ i) : v i = c.input i := ite_eq_left hi
  have low (i : Nat) (hi : i < c.frame.count) : v i = w i :=
    ite_eq_right (by have := c.frame.bounded; omega)
  refine ⟨v, ⟨?_,?_,?_⟩, regs, args 0 (by decide), args 1 (by decide), args 2 (by decide), high⟩
  · change _ =⋆ cells c.frame.start v c.frame.count ⋆ c.borrow.attach v c.caller
    rw [cells_congr low, Borrow.separate, c.borrow.kept high, ← Borrow.separate]
    exact hw
  · rw [low _ (by change _ < c.capacity+2; omega)]
    exact fp
  · rw [low _ (by change _ < c.capacity+2; omega)]
    exact lr

theorem begin_call {tail : Program}
    (link : c.linked m name .u64 tail) (fits : 24 ≤ c.final.size)
    (placed : Loaded m (c.origin name) (beginBody name)) :
    Eventually m.step (At m (c.origin name) (beginBody name) ((frozen c).filled 3))
      (m.atPC c.index c.initial) := by
  let a := frozen c
  have three : Loaded m (c.origin name) (third name) := placed
  have two := parameter_before (third_param name) three
  have left := parameter_exec a (first_param name) rfl (Nat.le_trans (show 8 ≤ 24 by decide) fits)
    (parameter_before (second_param name) two) ⟨by decide,a.initial.regs.X0.toNat_lt_size⟩
  have mid := parameter_exec a (second_param name) rfl (Nat.le_trans (show 16 ≤ 24 by decide) fits)
    two ⟨by decide,a.initial.regs.X1.toNat_lt_size⟩
  have right := parameter_exec a (third_param name) rfl fits three
    ⟨by decide,a.initial.regs.X2.toNat_lt_size⟩
  refine eventually_trans _ _ _ _ (a.prologue rfl (name := name) (tail := tail) (k := .u64) link) ?_
  intro q hq
  apply At.cases hq
  intro d hd
  refine eventually_trans _ _ _ _ (left d (Activation.filled_zero hd)) ?_
  intro q hq
  refine eventually_trans _ _ _ _ (mid.post hq) ?_
  intro q hq
  exact right.post hq

theorem scope (linked : Linked p m extra) (phase : Float) (rt : RuntimeLinked m extra)
    (out : c.caller = outside c.initial (Build.frameBytes c.final + 16) extra rest []) :
    Scope (world c name rt out) (vars p env phase) (beginBody name) := by
  apply Scope.bind (v := .stack 16)
  · apply Scope.bind (v := .stack 0)
    · refine ⟨by exact (by decide : 24 % 8 = 0),fun h => Or.inr h,fun h => False.elim h,?_,fun h => ⟨fun i hi => ((linked h).1 i hi).elim,(linked h).2⟩⟩
      intro i v h
      change #[LeanGen.Native.Slot.stack 8][i]? = some v at h
      cases i with
      | zero => obtain rfl : v = .stack 8 := (Option.some.inj h).symm; exact (by decide : 8 < 24)
      | succ i => rw [Array.getElem?_eq_none (by simp)] at h; contradiction
    · exact (by decide : 0 < 24)
  · exact (by decide : 16 < 24)

structure Inputs (c : Activation) (xs : Array UInt32) : Prop where
  length : c.initial.regs.X1.toNat = xs.size
  ptr : c.initial.regs.X2 = c.borrow.ptr
  size : c.borrow.size = xs.size * 4
  data : packet c.input bufferStart c.borrow.size = packed .u32 xs

theorem initial (linked : Linked p m extra) {d : MachineData} (rt : RuntimeLinked m extra)
    (out : c.caller = outside c.initial (Build.frameBytes c.final + 16) extra rest [])
    (input : Inputs c xs) (fits : 24 ≤ c.final.size) (h : (frozen c).filled 3 d) :
    Invariant (world c name rt out) (vars p (sizes xs.size) (Runtime.decode .f64 c.initial.regs.X0)) (beginBody name).dimensions
      σ (xs.toVector, ()) d := by
  let g := world c name rt out
  let env := sizes xs.size
  obtain ⟨w, hw, regs, phase, len, ptr, high⟩ := thaw h
  have inside : c.inside d := by
    refine ⟨⟨w,hw⟩, regs ▸ rfl, ?_⟩
    simp only [SavedRegs, regs, and_self]
  have addr : Raw env g (.ptr (element) σ) .fst (w 2) := by
    refine ⟨inferInstance,Nat.le_refl _,.here,rfl,?_⟩
    intro slots same
    have eq : slots 0 = bufferStart := same 0 (Nat.lt_succ_self 0)
    simp only [LocationPath.address,depth,eq, show Nat.toUInt64 0 = 0 by rfl,
      UInt64.add_zero, Activation.address, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self]
    exact ptr.trans input.ptr
  have room : 3 ≤ c.capacity := by have := c.space; omega
  have bs : Bindings g (imports p env) w :=
    ⟨fun h => False.elim h,fun h => ⟨fun i hi => ((linked h).1 i hi).elim,(linked h).2⟩⟩
  refine ⟨inside, w, hw, (bs.bind (σ := σ) (t := .f64) (v := .stack 0)
    (by exact (by decide : ¬8192 ≤ 0)) (.slot (i := 0) (by change 0 < c.capacity; omega))
    ⟨⟨by decide,(w 0).toNat_lt_size⟩,congrArg (Runtime.decode .f64) phase⟩).bind
    (v := .stack 16) (by exact (by decide : ¬8192 ≤ 2)) (.slot (i := 2) room) addr, ?_, ?_⟩
  · intro i v found
    change #[LeanGen.Native.Slot.stack 8][i]? = some v at found
    cases i with
    | zero =>
      obtain rfl : v = .stack 8 := (Option.some.inj found).symm
      exact ⟨by exact (by decide : ¬8192 ≤ 1),w 1,.slot (i := 1) (by change 1 < c.capacity; omega),
        (congrArg UInt64.toNat len).trans input.length⟩
    | succ i => rw [Array.getElem?_eq_none (by simp)] at found; contradiction
  · have size : extent env (element) = c.borrow.size := by
      rw [input.size]
      simp only [extent,cellCount,leafType,nativeType,LeanGen.Native.NativeType.bytes, Nat.mul_one]
      rfl
    refine ⟨trivial,?_,Nat.zero_le _,by exact (by decide : bufferStart % 8 = 0),.inr ⟨Nat.le_refl _,?_⟩,?_,inferInstance,
      inferInstance,Or.inr (Nat.le_refl _)⟩
    · apply (array_storage (env := env) (g := g) (k := .u32) (dim := .param 0)
        (ys := xs.toVector) input.size).mpr
      have eq : packet w bufferStart c.borrow.size = packet c.input bufferStart c.borrow.size := by
        unfold packet Words.bytes
        congr 1
        funext i
        simp only [high _ (by unfold bufferStart; omega : 8192 ≤ (bufferStart+i.val)/8)]
      rw [eq,input.data]
      exact packed_represents ..
    · change bufferStart + extent env (element) ≤ bufferStart + c.borrow.size
      rw [size]
      exact Nat.le_refl _
    · intro i _
      change 8192 ≤ (bufferStart+i)/8
      unfold bufferStart
      omega


theorem execute (der : Derived p) (linked : Linked p m extra) {tail : Program} {mid : BuildState} {v : Slot}
    (act : (statementAction p.target).run (beginBody name) = .ok (some v,mid))
    (last : (Build.load .X0 v).run mid = .ok ((),c.final))
    (link : c.linked m name .u64 tail) (rt : RuntimeLinked m extra)
    (out : c.caller = outside c.initial (Build.frameBytes c.final + 16) extra rest [])
    (input : Inputs c xs) :
    Observes m (eval p (Runtime.decode .f64 c.initial.regs.X0) xs) (output c .u32 .u64) (m.atPC c.index c.initial) := by
  let env := sizes xs.size
  let phase := Runtime.decode .f64 c.initial.regs.X0
  let g := world c name rt out
  obtain ⟨e, fits, _⟩ := limits der act last
  have final := c.loaded link
  have pl := final.before (Forward.load _ _ last)
  have run := (statement_sound (der (env := env) phase)).run (scope linked phase rt out) act
    ⟨pl,(Forward.load _ _ last).size⟩ rfl (xs.toVector,())
  refine Observes.before (begin_call link fits (pl.before e)) ?_
  intro q hq
  have exec := run.post (q := q) ⟨hq.1,initial linked rt out input fits hq.2⟩
  change Observes m (((p.source env phase) (xs.toVector,())).map fun y => (y.1,y.2.1.toArray)) _ _
  cases eq : (p.source env phase) (xs.toVector,()) with
  | error fault =>
    rw [eq] at exec
    cases fault <;> exact exec
  | ok y =>
    rw [eq] at exec
    refine eventually_trans _ _ _ _ exec ?_
    intro z hz
    apply At.cases hz
    rintro data ⟨w,state,_,_,_,raw,read,_,decoded⟩
    have array : Stored env g w element y.2.1 bufferStart := state.2.2.2.2.2.1
    have repr := (array_storage (k := .u32) (dim := .param 0) (ys := y.2.1) input.size).mp array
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

abbrev Meaning := Float → Array UInt32 → Except Semantics.Fault (UInt64 × Array UInt32)

def Runs (m : Image) (i bytes extra : Nat) (meaning : Meaning) : Prop :=
    ∀ (xs : Array UInt32) (initial : MachineData) (ra : Int64) (rest : DataMem),
      let addr := initial.regs.X2.toBitVec
      let saved := outside initial bytes extra rest []
      initial.regs.X1.toNat = xs.size → xs.size * 4 ≤ 2^64 →
      Call bytes (Eq ((packed .u32 xs).At addr) ⋆ saved) ra initial →
      Observes m (meaning (Runtime.decode .f64 initial.regs.X0) xs) (fun y q =>
        ∃ bs : List UInt8, bs.length = xs.size * 4 ∧ representsArray .u32 y.2 bs ∧
          q.pc = ra ∧ Ret bytes (Eq (bs.At addr) ⋆ saved) ra initial q.data ∧
          Runtime.decode .u64 q.data.regs.X0 = y.1) (m.atPC i initial)

/-- The observable result includes the complete buffer and the return
register. The call also has to restore the stack and preserve caller memory. -/
def Agrees (name : String) (f : Function) (deps : Image → Nat → Prop)
    (meaning : Meaning) : Prop :=
  ∃ bytes : Nat, bytes ≤ 32784 ∧ bytes % 16 = 0 ∧
    ∀ (m : Image) (i : Nat) (tail : Program), m.program.drop i = f.code ++ tail →
    m.program[i]? = some (.label name) ∧
    ∀ (extra : Nat), RuntimeLinked m extra → deps m extra →
    Runs m i bytes extra meaning

theorem correct {deps : Image → Nat → Prop} (der : Derived p) (built : Emitted p name f)
    (link : ∀ {m extra}, deps m extra → Linked p m extra) : Agrees name f deps (eval p) := by
  obtain ⟨v,mid,final,act,last,rfl⟩ := built
  obtain ⟨_,_,bound⟩ := limits der act last
  refine ⟨Build.frameBytes final + 16, by unfold Build.frameBytes; omega,
    by unfold Build.frameBytes; omega, ?_⟩
  intro m i tail linked
  refine ⟨Preservation.at_head linked, ?_⟩
  intro extra rt deps xs initial ra rest addr saved len fits call
  let b : Borrow := ⟨initial.regs.X2, xs.size * 4, fits⟩
  let w := Preservation.fillBuffer (Preservation.packed .u32 xs)
  have size : (Preservation.packed .u32 xs).length = b.size := (Preservation.packed_represents .u32 xs).1
  have data : Preservation.packet w bufferStart b.size = Preservation.packed .u32 xs := by
    rw [← size]
    exact Preservation.fillBuffer_bytes _
  have mem : b.attach w saved = Eq ((Preservation.packed .u32 xs).At addr) ⋆ saved := by
    rw [Borrow.separate, Borrow.part, ← data]
  rw [← mem] at call
  let c : Preservation.Activation := ⟨saved,ra,initial,final,bound,i,b,w,call⟩
  exact execute der (link deps) (c := c) (tail := tail) (rest := rest) act last linked rt
    rfl ⟨len,rfl,rfl,data⟩

theorem compile_correct (ok : compile name = .ok f) :
    Agrees name f (fun _ _ => True) (eval (reference generator)) :=
  correct derived (extract ok) (by intro m extra _ env ps k a b h; exact False.elim h)

end LeanGen.Examples.Mandelbrot.Reference

/-! ## Correctness of the optimized frame with its scalar helper -/

namespace LeanGen.Examples.Mandelbrot.Optimized
open LeanGen.AArch64 AArch64.Preservation
open AArch64Cde (kernelOperations operand)
open Reference (reference)

def Requires (m : Image) (extra : Nat) :=
  Callee m extra symbol params .u64 (Semantics.applyInputs params scalar)

theorem linked {m : Image} {extra : Nat} (h : Requires m extra) : Reference.Linked (model generator) m extra := by
  intro env ps k a b imp
  cases imp
  exact ⟨by simp [params],h⟩

variable {name : String} {f : Function}

theorem extract (ok : compile generator name = .ok f) : Reference.Emitted (model generator) name f := by
  obtain ⟨v,mid,final,run,last,rfl⟩ := Build.function_ok ok
  apply Reference.emitted (mid := mid) _ last
  refine (Reference.enter_body (frame kernelOperations (sample generator)) name).symm.trans ?_
  exact run

theorem compile_correct (ok : compile generator name = .ok f) :
    Reference.Agrees name f Requires (Reference.eval (model generator)) :=
  Reference.correct derived (extract ok) linked

/-- The two actual Kraken entry points implement one observable behavior,
including the return word, every buffer element and checked faults. -/
theorem refines_reference {ref fast : AArch64.Function} {refName fastName : String}
    (original : Reference.compile refName = .ok ref)
    (optimized : compile AArch64.generator fastName = .ok fast) :
    Reference.Agrees refName ref (fun _ _ => True) (Reference.eval (reference generator)) ∧
    Reference.Agrees fastName fast Requires (Reference.eval (reference generator)) := by
  refine ⟨Reference.compile_correct original, ?_⟩
  rw [← evaluation_eq (g := generator)]
  exact compile_correct optimized

end LeanGen.Examples.Mandelbrot.Optimized
