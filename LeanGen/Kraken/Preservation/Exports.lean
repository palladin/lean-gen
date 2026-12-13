import LeanGen.Kraken.Preservation.Budget
import LeanGen.Kraken.Preservation.Sound

/-! Procedure contracts compose in program order. A caller can use each
earlier definition with the stack space left below its own frame. -/

set_option autoImplicit false
namespace LeanGen.AArch64.Preservation
open CdeTop (Param ProcArgs)
open AArch64Cde (kernelOperations callee procedureAction)
open Kraken.AArch64.AAPCS64 Kraken.Stack Std.ExtHashMap

variable {env : Cde.Dim.Env} {ps : List Param} {r : Cde.Scalar} {name : String}
    {fs : Module} {need : Nat} {fn : Semantics.Function ps r} {f : Function}

/-- The caller may reserve more stack and may place other code around the
module. The runtime allowance is independent of the application stack. -/
def ModuleAgrees (fs : Module) (need : Nat) (name : String) (ps : List Param) (r : Cde.Scalar)
    (source : ProcArgs ps → Except Semantics.Fault r.denote) : Prop :=
  ∀ (m : Image) (front tail : Program), m.program = front ++ fs.program ++ tail →
  ∀ (extra bytes : Nat), RuntimeLinked m extra → need + extra ≤ bytes → bytes ≤ 2^64 →
    Callee m bytes name ps r source

/-- The semantic linker returns curried functions. Each invocation applies
all arguments before comparing with the machine result. -/
abbrev Implements (fs : Module) (need : Nat) (name : String) (ps : List Param) (r : Cde.Scalar)
    (fn : Semantics.Function ps r) : Prop :=
  ModuleAgrees fs need name ps r (Semantics.applyInputs ps fn)

theorem Implements.grow {more : Nat} (h : Implements fs need name ps r fn) (le : need ≤ more) :
    Implements fs more name ps r fn :=
  fun m front tail eq extra bytes rt room => h m front tail eq extra bytes rt (by omega)

def imports (env : Cde.Dim.Env) (fs : Module) (need : Nat) : Relation env where
  exp _ _ _ _ := False
  stm _ _ _ _ := False
  proc _ _ _ _ := False
  symbol ps r a b := Implements fs need (callee b).name ps r a

theorem available (fs : Module) (need : Nat) (env : Cde.Dim.Env) :
    (imports env fs need).Assumptions (Forward.stable env) :=
  ⟨fun h => False.elim h,fun _ => trivial⟩

/-- The selected function's code is a contiguous portion of the module. -/
def Located (fs : Module) (f : Function) :=
  ∃ left right : Program, fs.program = left ++ f.code ++ right

theorem Located.place {m : Image} {front tail : Program} (h : Located fs f)
    (link : m.program = front ++ fs.program ++ tail) :
    ∃ idx after, m.program.drop idx = f.code ++ after := by
  obtain ⟨left,right,found⟩ := h
  refine ⟨front.length + left.length,right ++ tail,?_⟩
  rw [← List.drop_drop,link,found]
  simp only [List.append_assoc,List.drop_left]

theorem selected_implements {t : CdeTop.Link.Term} (valid : Native.Leaf.Inline fn t)
    (selected : leaf? ⟨name,ps,r,t⟩ = some f) (loc : Located fs f) :
    Implements fs need name ps r fn := by
  obtain ⟨rfl,rfl⟩ := selector_signature selected
  intro m front tail link extra bytes rt room fit
  obtain ⟨idx,after,placed⟩ := loc.place link
  obtain ⟨label,run⟩ := Leaf.inline_exec valid selected placed
  refine ⟨idx,label,?_⟩
  intro xs d ra P inputs call
  have input : Runtime.decode .u64 d.regs.X0 = xs := inputs.1.2
  have decode (v : UInt64) : Runtime.decode .u64 v = v := by
    rw [Runtime.decode,← Cde.Scalar.toBits_u64,Cde.Scalar.ofBits_toBits]
  rw [decode] at input
  have exec := m.lift (run d ra call.2.1)
  obtain ⟨q,_,val,_⟩ := reached (m := m) exec
  change Observes m (fn xs) _ _
  rw [← input,val]
  refine eventually_weaken _ _ _ _ ?_ exec
  rintro z ⟨pc,value,eq⟩
  have same := Except.ok.inj (value.symm.trans val)
  refine ⟨pc,?_,⟨by decide,z.data.regs.X0.toNat_lt_size⟩,(decode _).trans same⟩
  rw [eq]
  exact ⟨rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,call.2.2⟩

theorem regular_implements {body : kernelOperations.Proc ps r}
    (compiled : Build.function name (.scalar r) (procedureAction body) = .ok f)
    (entered : ∀ (xs : ProcArgs ps) (ret : Slot) (mid : BuildState),
      (procedureAction body).run {name} = .ok (ret,mid) →
        Entry (dimensions ps xs) r (imports (dimensions ps xs) fs need) {name}
          (actuals ps xs) (Semantics.applyInputs ps fn xs) ret mid)
    (loc : Located fs f) :
    ∃ bytes, bytes ≤ 32784 ∧ bytes % 16 = 0 ∧ Implements fs (need+bytes) name ps r fn := by
  obtain ⟨ret,mid,final,built,last,rfl⟩ := Build.function_ok compiled
  have load := Forward.load _ _ last
  have bound : final.size ≤ 32768 := by
    obtain ⟨xs⟩ := has_inputs ps
    have room := ((entered xs ret mid built).forward_of (available ..)).2.2
    have fresh := load.space
    dsimp only at room
    omega
  let frame := Build.frameBytes final + 16
  have frameBound : frame ≤ 32784 := by unfold frame Build.frameBytes; omega
  refine ⟨frame,frameBound,by unfold frame Build.frameBytes; omega,?_⟩
  intro m front tail linked extra total runtime budget fit
  obtain ⟨idx,after,placed⟩ := loc.place linked
  refine ⟨idx,at_head placed,?_⟩
  intro xs d ra P inputs call
  let remain := total - frame
  let caller := Reserve remain (d.regs.SP.toBitVec - BitVec.ofNat 64 frame) ⋆ P
  have split := reserve_split (show frame ≤ total by omega) fit d.regs.SP.toBitVec P
  have enter : Call frame caller ra d :=
    ⟨call.1,call.2.1,by rw [← split]; exact call.2.2⟩
  let c : Activation := ⟨caller,ra,d,final,bound,idx,.empty,fun _ => 0,enter⟩
  have link : c.linked m name r after := placed
  have totalFit : remain ≤ 2^64 := by unfold remain; omega
  let g : World := ⟨m,c.origin name,c,remain,P,runtime.grow (by unfold remain; omega) totalFit,
    by rw [c.offset],fun _ => 0,fun _ => False,0⟩
  let env := dimensions ps xs
  have prior : Scope g (imports env fs need) {name} :=
    ⟨rfl,fun h => False.elim h,fun h => False.elim h,by simp,
      fun h => ⟨fun _ _ => rfl,h m front tail linked extra remain runtime (by unfold remain; omega) totalFit⟩⟩
  obtain ⟨R,s,a,b,formals,derived,value,run⟩ := (entered xs ret mid built).opened
  have scope := formals.scope prior
  have step := Forward.result (derived.interpret Forward.laws scope.stable) run
  have pl := c.loaded link
  have midPlaced := pl.before load
  have size : s.size ≤ c.final.size := Nat.le_trans step.size load.size
  have setup := formals.execute c rfl size (midPlaced.before step) inputs
  rw [value]
  refine Observes.before (c.prologue rfl link) ?_
  intro q hq
  apply At.cases hq
  intro data hd
  refine Observes.before (setup data (Activation.filled_zero hd)) ?_
  intro q hq
  apply At.cases hq
  rintro data' ⟨⟨w,hw,values⟩,regs,_⟩
  have inside : c.inside data' := by
    refine ⟨⟨w,hw⟩,regs ▸ rfl,?_⟩
    simp only [SavedRegs,regs,and_self]
  obtain ⟨bindings,ds⟩ := formals.inputs (g := g) inputs (fun _ h => h) rfl size values
    ⟨fun h => False.elim h,prior.linked⟩ (by simp [Dims])
  have pre : Invariant g R s.dimensions .empty () data' := ⟨inside,w,hw,bindings,ds,trivial⟩
  unfold AArch64Cde.resultAction AArch64Cde.result Native.Generator.result at run
  obtain ⟨v,t,act,done⟩ := Build.bind_ok run
  cases v with
  | none => contradiction
  | some v =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj done)
    have actual := (statement_sound derived).run scope act ⟨midPlaced,load.size⟩ rfl () data' pre
    change Observes m ((a ()).map Prod.fst) _ _
    cases eq : a () with
    | error fault =>
      rw [eq] at actual
      cases fault <;> exact actual
    | ok y =>
      rw [eq] at actual
      refine eventually_trans _ _ _ _ actual ?_
      intro z hz
      apply At.cases hz
      rintro data ⟨w',state,_,_,_,raw,read,adm,decoded⟩
      obtain ⟨⟨_,sp,saved⟩,⟨mem,fp,lr⟩,_⟩ := state
      apply m.prefix
      apply load_exec (r := data.regs) (flags := data.status) last pl sp read _ data.dmem mem
      intro mem' held
      apply Eventually.done
      have done := c.epilogue_register link (w := w') (x := y.1)
        (d := ⟨{data.regs with X0 := raw}, data.status,mem'⟩)
        ⟨held,fp,lr⟩ ⟨⟨_,held,fp,lr⟩,sp,saved⟩ decoded
      refine eventually_weaken _ _ _ _ ?_ done
      rintro q ⟨⟨pc,⟨sp,saved,mem⟩,decode⟩,same⟩
      refine ⟨pc,⟨sp,saved,?_⟩,?_,decode⟩
      · rw [split]
        exact mem
      · rw [same]
        exact adm

end LeanGen.AArch64.Preservation
