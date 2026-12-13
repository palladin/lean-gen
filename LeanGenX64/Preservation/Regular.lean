import LeanGenX64.Preservation.Activation
/-! Correctness of the regular stack path, with an arbitrary set of previously
proved procedures available to the body. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
namespace LeanGen.X64.Preservation
open CdeTop (Param ProcArgs Kernel)
open X64Cde (kernelOperations)
open Kraken.X64.SysV Kraken.Stack Std.ExtHashMap

variable {ps : List Param} {r : Cde.Scalar} {name : String} {m : Image}
    {mid final : BuildState} {ret : Slot} {src : ProcArgs ps → Except Semantics.Fault r.denote}

theorem has_inputs (ps : List Param) : Nonempty (ProcArgs ps) := by
  induction ps with
  | nil => exact ⟨()⟩
  | cons p ps ih =>
    obtain ⟨args⟩ := ih
    cases p with
    | base k => exact ⟨ProcArgs.cons _ _ (k.ofBits 0) args⟩
    | array k => exact ⟨ProcArgs.cons _ _ #[] args⟩


def words : List Actual → Nat
  | [] => 0
  | .scalar .. :: rest => words rest + 1
  | .array .. :: rest => words rest + 2

theorem words_actuals (ps : List Param) (xs : ProcArgs ps) :
    words (actuals ps xs) = arity ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => cases p <;> simp only [actuals,words,ih,arity]

theorem Formals.params {env : Cde.Dim.Env} {R S : Relation env} {s u : BuildState} {as : List Actual}
    (h : Formals env R s as S u) : u.params.size = s.params.size + words as := by
  induction h with
  | nil => rfl
  | scalar p _ ih =>
    rw [ih,(parameter_code p).2.2,words]
    omega
  | array _ p q _ ih =>
    rw [ih,words]
    dsimp only
    rw [(parameter_code q).2.2,(parameter_code p).2.2]
    omega

def Closed (R : ∀ env, Relation env) : Prop :=
  ∀ {env σ t a b}, (R env).exp σ t a b → False

def Entries (R : ∀ env, Relation env) (name : String) (ps : List Param) (r : Cde.Scalar)
    (src : ProcArgs ps → Except Semantics.Fault r.denote) (ret : Slot) (mid : BuildState) :=
  ∀ xs : ProcArgs ps, let env := dimensions ps xs
    Entry env r (R env) {name} (actuals ps xs) (src xs) ret mid

theorem shape {R : ∀ env, Relation env} (closed : Closed R)
    (entered : Entries R name ps r src ret mid)
    (last : (Build.load .arg0 ret).run mid = .ok ((),final)) :
    final.size ≤ 32768 ∧ final.params.size = arity ps := by
  obtain ⟨xs⟩ := has_inputs ps
  obtain ⟨S,u,_,_,formals,derived,_,run⟩ := (entered xs).opened
  have ctx : (R (dimensions ps xs)).Assumptions (Forward.stable _) :=
    ⟨fun h => (closed h).elim,fun _ => trivial⟩
  have room := ((entered xs).forward_of ctx).2.2
  have step := Forward.result (derived.interpret Forward.laws (formals.forward ctx).1) run
  have load := Forward.load _ _ last
  have := load.space
  refine ⟨by dsimp only at room; omega,?_⟩
  rw [load.params,step.params,formals.params,words_actuals]
  simp

theorem Invocation.conforms {v : Invocation} {P : DataMem → Prop} {as : List Actual}
    (inputs : Conforms (given v.n v.t v.x v.y) P 0 as) :
    Conforms v.initial.regs (v.saved P) 0 as := by
  have eq : arg v.initial.regs = arg (given v.n v.t v.x v.y) := by
    funext j
    exact arg_sp _ _ j
  have replace {j : Nat} {xs : List Actual} (h : Conforms (given v.n v.t v.x v.y) P j xs) :
      Conforms v.initial.regs P j xs := by
    induction xs generalizing j with
    | nil => trivial
    | cons a xs ih =>
      cases a <;> simp only [Conforms,eq] at h ⊢
      · exact ⟨h.1,ih h.2⟩
      · exact ⟨h.1,h.2.1,ih h.2.2⟩
  have h := replace inputs
  unfold saved Frame.Saved Frame.Arguments
  dsimp only
  repeat' apply Conforms.frame
  split
  · exact h.frame.frame
  · split
    · exact h.frame
    · exact h

def cost (ps : List Param) (final : BuildState) :=
  Frame.frameBytes final + 40 + callBytes (arity ps)

theorem cost_bound (ps : List Param) (bound : final.size ≤ 32768) :
    cost ps final ≤ 32832 ∧ cost ps final % 16 = 0 := by
  unfold cost Frame.frameBytes callBytes
  split <;> omega

theorem regular {R : ∀ env, Relation env} (closed : Closed R)
    (entered : Entries R name ps r src ret mid)
    (last : (Build.load .arg0 ret).run mid = .ok ((),final))
    {idx offset : Nat} {tail : Program}
    (placed : m.program.drop idx = Frame.procedure name final.params.size (Frame.frameBytes final)
      (segment final.code.toList (Frame.bodyIndex final offset)) ++ tail)
    {extra total need : Nat} (rt : RuntimeLinked m extra)
    (budget : need + cost ps final + extra ≤ total) (fit : total ≤ 2^64)
    (linked : ∀ {env ps' r' a b}, (R env).symbol ps' r' a b → ∀ {bytes},
      need + extra ≤ bytes → bytes ≤ 2^64 →
      Callee m bytes (X64Cde.callee b).name ps' r' (Semantics.applyInputs ps' a)) :
    Callee m total name ps r src := by
  obtain ⟨bound,params⟩ := shape closed entered last
  rw [params] at placed
  unfold cost at budget
  refine ⟨idx,Frame.head (tail := _ ++ tail) placed,by omega,?_⟩
  intro xs d x y ra P
  dsimp only
  intro inputs call
  let remain := total - (Frame.frameBytes final + 40 + callBytes (arity ps))
  have room : need + extra ≤ remain := by unfold remain; omega
  have valid : remain ≤ 2^64 := by unfold remain; omega
  have num : Frame.frameBytes final + remain + 40 = total - callBytes (arity ps) := by
    unfold remain; omega
  let v : Invocation := ⟨d,ra,arity ps,x,y,final,bound,remain,call.1,by omega⟩
  have sizeEq : v.depth = total - callBytes (arity ps) := num
  have layout : v.located m name idx offset tail := placed
  rw [← sizeEq] at call
  let c := v.activation P
  let g : World := ⟨m,v.origin idx offset,c,remain,v.saved P,rt.grow (by omega) valid,
    rfl,fun _ => 0,fun _ => False,0⟩
  let env := dimensions ps xs
  have prior : Scope g (R env) {name} :=
    ⟨rfl,fun h => False.elim h,fun h => (closed h).elim,by simp,fun h => ⟨fun _ _ => rfl,linked h room valid⟩⟩
  obtain ⟨S,s,a,b,formals,derived,value,run⟩ := (entered xs).opened
  have scope := formals.scope prior
  have step := Forward.result (derived.interpret Forward.laws scope.stable) run
  have pl := Invocation.loaded layout
  have load := Forward.load _ _ last
  have midPlaced := pl.before load
  have size : s.size ≤ c.final.size := Nat.le_trans step.size load.size
  have passed := Invocation.conforms (v := v) (P := P) (as := actuals ps xs) inputs
  have setup := formals.execute c rfl size (midPlaced.before step) passed
  rw [value]
  refine Observes.before (Invocation.prologue layout call) ?_
  intro q hq
  apply At.cases hq
  intro data hd
  refine Observes.before (setup data (Activation.filled_zero hd)) ?_
  intro q hq
  apply At.cases hq
  rintro data' ⟨⟨w,hw,values⟩,regs,df⟩
  have inside : c.inside data' := ⟨⟨w,hw⟩,by rw [regs],by rw [regs],by rw [regs],df⟩
  obtain ⟨bindings,ds⟩ := formals.inputs (g := g) passed (fun _ h => h) rfl size values
    ⟨fun h => (closed h).elim,prior.linked⟩ (by simp [Dims])
  have pre : Invariant g S s.dimensions .empty () data' := ⟨inside,w,hw,bindings,ds,trivial⟩
  unfold X64Cde.resultAction X64Cde.result Native.Generator.result at run
  obtain ⟨slot,t,act,done⟩ := Build.bind_ok run
  cases slot with
  | none => contradiction
  | some slot =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj done)
    have actual := (statement_sound derived).run scope act ⟨midPlaced,load.size⟩ rfl () data' pre
    change Observes m ((a ()).map Prod.fst) _ _
    cases eq : a () with
    | error fault =>
      rw [eq] at actual
      cases fault <;> exact actual
    | ok result =>
      rw [eq] at actual
      refine eventually_trans _ _ _ _ actual ?_
      intro z hz
      apply At.cases hz
      rintro data ⟨w',state,_,_,_,raw,read,adm,decoded⟩
      apply Reaches.run _ state.1 state.2.1
      apply load_exec last pl state.1.2.1 read
      intro zs mem held
      refine Invocation.epilogue (P := P) layout state.1.2.2.1 state.1.2.2.2.1 rfl (c.leave held) ?_
      intro out restored same
      rw [sizeEq] at restored
      change out.regs.rax = raw at same
      exact ⟨rfl,restored,same.symm ▸ adm,by rw [same]; exact decoded⟩

end LeanGen.X64.Preservation
