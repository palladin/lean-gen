import LeanGen.Examples.Mandelbrot.Correctness
import LeanGenX64.MutArrayPreservation

/-! Entry contract for the generated Mandelbrot frame. The first register
holds the phase, followed by the length and pointer of a writable array. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 540000

namespace LeanGen.Examples.Mandelbrot.X86
open Reference (σ element reference Model Derived imports vars project)
open LeanGen.X64 X64.Preservation X64.Preservation.Writable
open Cde (Region Dim)
open X64Cde (kernelOperations operand statementAction resultAction)
open Kraken.X64.SysV Std.ExtHashMap

variable {env : Dim.Env} {name : String} {f : Function} {xs : Array UInt32}

def Linked (p : Model generator) (m : Image) (extra : Nat) : Prop :=
  ∀ {env ps k a b}, p.symbols env ps k a b →
    (∀ i, CdeTop.Param.array i ∉ ps) ∧
    Callee m extra (X64Cde.callee b).name ps k (Semantics.applyInputs ps a)

variable {p : Model generator}

def first (name : String) := spill {name} (.scalar .f64) .arg0
def second (name : String) := spill (first name) .size .arg1
def third (name : String) := spill (second name) .ptr .arg2
def beginBody (name : String) := {third name with dimensions := #[.stack 8]}

def compile (name : String) :=
  X64Cde.compileProc name (Kernel.frameProc X64Cde.top)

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
      (Build.load .arg0 v).run mid = .ok ((),final) ∧
      ∀ off, segment f.code off = Frame.procedure name final.params.size (Frame.frameBytes final)
        (segment final.code.toList (Frame.bodyIndex final off))

theorem emitted {action : Build Slot}
    (built : Build.function name (.scalar .u64) action = .ok f)
    (start : action.run {name} = (resultAction p.target).run (beginBody name)) :
    Emitted p name f := by
  obtain ⟨final,run,shape⟩ := Frame.function_layout built
  obtain ⟨v,mid,raw,last⟩ := Build.bind_ok (a := action) (b := Build.load .arg0) run
  rw [start] at raw
  unfold resultAction X64Cde.result Native.Generator.result at raw
  obtain ⟨val,t,act,done⟩ := Build.bind_ok raw
  cases val with
  | none => contradiction
  | some a =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj done)
    exact ⟨a,t,final,act,last,shape⟩

private theorem checked {a b : Function} (h : Module.verify (fun fn => #[fn]) a = .ok b) :
    a = b := by
  unfold Module.verify at h
  cases eq : Module.check #[a] with
  | error msg => simp [eq] at h; contradiction
  | ok u => simp only [eq] at h; exact Except.ok.inj h

theorem extract (ok : compile name = .ok f) : Emitted (reference generator) name f := by
  unfold compile X64Cde.compileProc Native.Generator.compileProc at ok
  obtain ⟨_, _, emit⟩ := CdeTop.exists_of_bind_eq_ok ok
  obtain ⟨fn, built, out⟩ := CdeTop.exists_of_bind_eq_ok emit
  rw [project] at built
  change Module.verify (fun a => #[a]) fn = .ok f at out
  obtain rfl := checked out
  apply emitted built
  exact enter_body (Kernel.frame kernelOperations) name

theorem fast_extract (ok : Optimized.compile generator name = .ok f) :
    Emitted (Optimized.model generator) name f :=
  emitted ok (enter_body (Optimized.frame kernelOperations (Optimized.sample generator)) name)

variable {m : Image} {c : Activation} {extra : Nat} {rest : DataMem → Prop} {o : Origin} {initialWords : Words}

theorem first_param (name : String) :
    (Build.parameter (.scalar .f64)).run {name} = .ok (.stack 0,first name) := by rfl'
theorem second_param (name : String) :
    (Build.parameter .size).run (first name) = .ok (.stack 8,second name) := by rfl'
theorem third_param (name : String) :
    (Build.parameter .ptr).run (second name) = .ok (.stack 16,third name) := by rfl'

theorem limits (der : Derived p) {v : Slot} {mid final : BuildState}
    (act : (statementAction p.target).run (beginBody name) = .ok (some v,mid))
    (last : (Build.load .arg0 v).run mid = .ok ((),final)) :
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

theorem thaw {c : Activation} {d : MachineData} {input : Words} (h : (frozen c input).filled 3 d) :
    ∃ w, c.storage w d ∧ d.regs = c.regs ∧ d.df = false ∧
      w 0 = c.initial.regs.rdi ∧ w 1 = c.initial.regs.rsi ∧ w 2 = c.initial.regs.rdx ∧ ∀ i, 8192 ≤ i → w i = input i := by
  obtain ⟨⟨w,hw,args⟩,regs,df⟩ := h
  let v : Words := fun i => if 8192 ≤ i then input i else w i
  have high (i : Nat) (hi : 8192 ≤ i) : v i = input i := ite_eq_left hi
  have low (i : Nat) (hi : i < c.frame.count) : v i = w i :=
    ite_eq_right (by have := c.frame.bounded; omega)
  refine ⟨v, ?_, regs, df, args 0 (by decide), args 1 (by decide), args 2 (by decide), high⟩
  · change _ =⋆ cells c.frame.start v c.frame.count ⋆ c.borrow.attach v c.caller
    rw [cells_congr low, Borrow.separate, c.borrow.kept high, ← Borrow.separate]
    exact hw

theorem begin_call {c : Activation} {m : Image} {o : Origin} {input : Words} {d : MachineData}
    (start : (frozen c input).start d) (fits : 24 ≤ c.final.size)
    (placed : Loaded m o (beginBody name)) :
    Eventually m.step (At m o (beginBody name) ((frozen c input).filled 3))
      (m.atPC o.pc d) := by
  let a := frozen c input
  have three : Loaded m o (third name) := placed
  have two := parameter_before (third_param name) three
  have left := parameter_exec a (first_param name) rfl (Nat.le_trans (show 8 ≤ 24 by decide) fits)
    (parameter_before (second_param name) two) ⟨by decide,a.initial.regs.rdi.toNat_lt_size⟩
  have mid := parameter_exec a (second_param name) rfl (Nat.le_trans (show 16 ≤ 24 by decide) fits) two
    ⟨by decide,a.initial.regs.rsi.toNat_lt_size⟩
  have right := parameter_exec a (third_param name) rfl fits three
    ⟨by decide,a.initial.regs.rdx.toNat_lt_size⟩
  refine eventually_trans _ _ _ _ (left d (Activation.filled_zero start)) ?_
  intro q hq
  refine eventually_trans _ _ _ _ (mid.post hq) ?_
  intro q hq
  exact right.post hq


theorem scope (linked : Linked p m extra) (phase : Float) (rt : RuntimeLinked m extra)
    (out : c.caller = Kraken.Stack.Reserve extra c.sp.toBitVec ⋆ rest) :
    Scope (world c o rt out) (vars p env phase) (beginBody name) := by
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

structure Inputs (c : Activation) (initialWords : Words) (xs : Array UInt32) : Prop where
  length : c.initial.regs.rsi.toNat = xs.size
  ptr : c.initial.regs.rdx = c.borrow.ptr
  size : c.borrow.size = xs.size * 4
  data : packet initialWords bufferStart c.borrow.size = packed .u32 xs

theorem initial (linked : Linked p m extra) {d : MachineData} (rt : RuntimeLinked m extra)
    (out : c.caller = Kraken.Stack.Reserve extra c.sp.toBitVec ⋆ rest)
    (input : Inputs c initialWords xs) (fits : 24 ≤ c.final.size) (h : (frozen c initialWords).filled 3 d) :
    Invariant (world c o rt out) (vars p (sizes xs.size) (Runtime.decode .f64 c.initial.regs.rdi)) (beginBody name).dimensions
      σ (xs.toVector, ()) d := by
  let g := world c o rt out
  let env := sizes xs.size
  obtain ⟨w, hw, regs, df, phase, len, ptr, high⟩ := thaw h
  have inside : c.inside d := by
    refine ⟨⟨w,hw⟩, regs ▸ rfl, ?_⟩
    exact ⟨by rw [regs], by rw [regs], df⟩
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
      have eq : packet w bufferStart c.borrow.size = packet initialWords bufferStart c.borrow.size := by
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


theorem execute (der : Derived p) (linked : Linked p m extra) {mid : BuildState} {v : Slot} {d : MachineData}
    (act : (statementAction p.target).run (beginBody name) = .ok (some v,mid))
    (last : (Build.load .arg0 v).run mid = .ok ((),c.final))
    (final : Loaded m o c.final) (rt : RuntimeLinked m extra)
    (out : c.caller = Kraken.Stack.Reserve extra c.sp.toBitVec ⋆ rest)
    (input : Inputs c initialWords xs) (start : (frozen c initialWords).start d) :
    Observes m (Reference.eval p (Runtime.decode .f64 c.initial.regs.rdi) xs) (fun y => At m o c.final (output c .u32 .u64 y)) (m.atPC o.pc d) := by
  let env := sizes xs.size
  let phase := Runtime.decode .f64 c.initial.regs.rdi
  let g := world c o rt out
  obtain ⟨e, fits, _⟩ := limits der act last
  have pl := final.before (Forward.load _ _ last)
  have run := (statement_sound (der (env := env) phase)).run (scope (o := o) linked phase rt out) act
    ⟨pl,(Forward.load _ _ last).size⟩ rfl (xs.toVector,())
  refine Observes.before (begin_call start fits (pl.before e)) ?_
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
    apply Reaches.run _ state.1 state.2.1
    apply load_exec last final state.1.2.1 read
    intro zs mem held
    have done := c.leave (w := w) held
    rw [Borrow.separate] at done
    exact Eventually.done _ ⟨rfl,_,packet_length,repr,
      ⟨⟨_,held⟩,state.1.2.1,state.1.2.2.1,state.1.2.2.2.1,rfl⟩,decoded,done⟩

private theorem separate (v : Invocation) (n : v.n = 3) (P Q : DataMem → Prop) :
    (v.activation (Q ⋆ P)).caller = Q ⋆ (v.activation P).caller := by
  simp only [Invocation.activation,Invocation.saved,n,Frame.Arguments,show ¬ 8 ≤ 3 by decide,
    show ¬ 7 ≤ 3 by decide,↓reduceIte,Frame.Saved]
  simp only [← sep_assoc]
  rw [sep_assoc _ Q P,sep_comm_l]
  simp only [← sep_assoc]

private theorem frozen_eq (v : Invocation) (n : v.n = 3) (P : DataMem → Prop)
    (b : Borrow) (w : Words) :
    v.activation (b.attach w P) = Writable.frozen (v.activation P b) w := by
  have eq : (v.activation (b.attach w P)).caller = b.attach w (v.activation P).caller := by
    rw [Borrow.separate,Borrow.separate,separate v n]
  change {v.activation P with caller := (v.activation (b.attach w P)).caller} =
    {v.activation P with caller := b.attach w (v.activation P).caller}
  rw [eq]

abbrev Meaning := Float → Array UInt32 → Except Semantics.Fault (UInt64 × Array UInt32)

/-- The caller lends one buffer. The reservation counts the return address. -/
def Runs (m : Image) (i total : Nat)
    (source : Meaning) : Prop :=
  ∀ (xs : Array UInt32) (initial : MachineData) (ra : Int64) (rest : DataMem → Prop),
    let addr := initial.regs.rdx.toBitVec
    initial.regs.rsi.toNat = xs.size → xs.size * 4 ≤ 2^64 →
    Kraken.X64.SysV.Call (total-8) (Eq ((packed .u32 xs).At addr) ⋆ rest) ra initial →
    Observes m (source (Runtime.decode .f64 initial.regs.rdi) xs) (fun y q =>
      ∃ bs : List UInt8, bs.length = xs.size * 4 ∧ representsArray .u32 y.2 bs ∧
        q.pc = ra ∧ Ret (total-8) (Eq (bs.At addr) ⋆ rest) ra initial q.data ∧
        Runtime.decode .u64 q.data.regs.rax = y.1) (m.atPC i initial)

/-- The entry may occur at any offset in a larger Kraken module. -/
def Agrees (name : String) (f : Function) (deps : Image → Nat → Prop)
    (source : Meaning) : Prop :=
  ∃ need : Nat, need ≤ 32816 ∧ need % 16 = 0 ∧
    ∀ (m : Image) (i off : Nat) (tail : Program), m.program.drop i = segment f.code off ++ tail →
    m.program[i]? = some (.label name) ∧
    ∀ extra total : Nat, RuntimeLinked m extra → need + extra ≤ total → total ≤ 2^64 →
      deps m (total-need) → Runs m i total source

theorem correct {deps : Image → Nat → Prop} (der : Derived p) (built : Emitted p name f)
    (link : ∀ {m extra}, deps m extra → Linked p m extra) : Agrees name f deps (Reference.eval p) := by
  obtain ⟨slot,mid,final,act,last,shape⟩ := built
  obtain ⟨step,_,bound⟩ := limits der act last
  have params : final.params.size = 3 := by rw [((step.trans (Forward.load _ _ last)).params)]; rfl
  refine ⟨Frame.frameBytes final + 48, by unfold Frame.frameBytes; omega,
    by unfold Frame.frameBytes; omega, ?_⟩
  intro m i off tail linked
  rw [shape, params] at linked
  refine ⟨Frame.head (tail := _ ++ tail) linked, ?_⟩
  intro extra total rt budget fit deps xs initial ra rest addr len fits call
  let b : Borrow := ⟨initial.regs.rdx, xs.size * 4, fits⟩
  let w := fillBuffer (packed .u32 xs)
  have size : (packed .u32 xs).length = b.size := (packed_represents .u32 xs).1
  have data : packet w bufferStart b.size = packed .u32 xs := by
    rw [← size]
    exact fillBuffer_bytes _
  have mem : b.attach w rest = Eq ((packed .u32 xs).At addr) ⋆ rest := by
    rw [Borrow.separate, Borrow.part, ← data]
  rw [← mem] at call
  let remain := total - (Frame.frameBytes final + 48)
  have num : Frame.frameBytes final + remain + 40 = total - 8 := by unfold remain; omega
  let v : Invocation := ⟨initial,ra,3,0,0,final,bound,remain,call.1,by omega⟩
  have depth : v.depth = total - 8 := num
  rw [← depth] at call
  let c := v.activation rest b
  have placed : v.located m name i off tail := linked
  have start := Invocation.prologue (P := b.attach w rest) placed call
  rw [frozen_eq v rfl] at start
  refine Observes.before start ?_
  intro q hq
  apply At.cases hq
  intro d hd
  have runtime := rt.grow (total := remain) (by unfold remain; omega) (by unfold remain; omega)
  have run := execute der (link deps) (c := c) (initialWords := w) (rest := v.saved rest)
    act last (Invocation.loaded placed) runtime rfl ⟨len,rfl,rfl,data⟩ hd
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
  refine Invocation.epilogue placed inside.2.2.1 inside.2.2.2.1 inside.2.2.2.2 done ?_
  intro out restored eq
  rw [depth] at restored
  exact ⟨bs,length,repr,rfl,restored,by rw [eq]; exact decode⟩

def Requires (m : Image) (extra : Nat) :=
  Callee m extra Optimized.symbol Optimized.params .u64 (Semantics.applyInputs Optimized.params Optimized.scalar)

theorem refines_reference {ref fast : Function} {refName fastName : String}
    (original : compile refName = .ok ref)
    (optimized : Optimized.compile generator fastName = .ok fast) :
    Agrees refName ref (fun _ _ => True) (Reference.eval (reference generator)) ∧
    Agrees fastName fast Requires (Reference.eval (reference generator)) := by
  refine ⟨correct Reference.derived (extract original) ?_,?_⟩
  · intro m extra _ env ps k a b h
    exact False.elim h
  · rw [← Optimized.evaluation_eq (g := generator)]
    apply correct Optimized.derived (fast_extract optimized)
    intro m extra req env ps k a b h
    cases h
    exact ⟨by simp [Optimized.params],req⟩

end LeanGen.Examples.Mandelbrot.X86
