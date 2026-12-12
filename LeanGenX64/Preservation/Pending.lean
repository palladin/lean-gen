import LeanGenX64.Preservation.CallStep

/-! Prefixes of a curried call evaluate operands from left to right.
The continuation enters the callee only when all operands have succeeded. -/

set_option autoImplicit false
namespace LeanGen.X64.Preservation
open Cde (Region Ty Dim)
open CdeTop (Param)
open CdeTop.Operations (Derives)
open X64Cde (kernelOperations operand expressionAction applyCall)

variable {env : Dim.Env} {R : Relation env} {σ : Region} {k r : Cde.Scalar} {ps : List Param}
    {f : X64.Function} {args : Build (Array Slot)}

abbrev PartialProc (env : Dim.Env) (σ : Region) (r : Cde.Scalar) (ps : List Param) :=
  σ.denoteIn env → Except Semantics.Fault (Semantics.Proc r ps)

structure Pending (R : Relation env) (σ : Region) (r : Cde.Scalar) (ps : List Param)
    (a : PartialProc env σ r ps) (f : X64.Function) (args : Build (Array Slot)) : Prop where
  forward : ∀ {g s}, Scope g R s → Forward args
  run : ∀ {g s u vs}, Scope g R s → args.run s = .ok (vs,u) → Placed g u → depth σ ≤ g.level →
    ∀ st w, Simulates g.image g.origin s u (a st) (State g R s σ st w)
      (fun fn data => ∃ w', State g R u σ st w' data ∧ Kept s w w' ∧ Prepared g u w' f.name ps r fn vs)

def Applied (R : Relation env) (σ : Region) (ps : List Param) (r : Cde.Scalar)
    (a : CdeTop.Call ((Semantics.kernelOperations env).Exp σ) r ps)
    (b : CdeTop.Call (kernelOperations.Exp σ) r ps) : Prop :=
  ∃ (fn : PartialProc env σ r ps), ∃ f args, a = Semantics.applyProc ps fn ∧
    b = applyCall f ps args ∧ Pending R σ r ps fn f args

theorem Applied.invoke {a : (Semantics.kernelOperations env).Symbol ps r}
    {b : kernelOperations.Symbol ps r} (h : R.symbol ps r a b) :
    Applied R σ ps r ((Semantics.kernelOperations env).call a) (kernelOperations.call b) := by
  refine ⟨fun _ => .ok (Semantics.enter ps a),X64Cde.callee b,pure #[],rfl,rfl,
    fun _ => Forward.pure _,?_⟩
  intro g s u vs ctx built _ _ st w
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj built)
  obtain ⟨plain,run⟩ := ctx.linked h
  exact Simulates.pure fun _ pre => ⟨_,pre,.refl _ _,Prepared.start plain run⟩

theorem Applied.scalar {a : CdeTop.Call ((Semantics.kernelOperations env).Exp σ) r (.base k :: ps)}
    {b : CdeTop.Call (kernelOperations.Exp σ) r (.base k :: ps)}
    {x : (Semantics.kernelOperations env).Exp σ (.scalar k)} {y : kernelOperations.Exp σ (.scalar k)}
    (prior : Applied R σ (.base k :: ps) r a b)
    (dx : Derives R (.exp σ (.scalar k)) x y) (arg : Expression R x y) :
    Applied R σ ps r (a x) (b y) := by
  obtain ⟨fn,f,args,rfl,rfl,ready⟩ := prior
  refine ⟨fun st => do return (← fn st) (← x st),f,
    (do return (← args).push (← expressionAction y)),rfl,rfl,?_,?_⟩
  · intro g s ctx
    exact (ready.forward ctx).bind fun _ => (ctx.expr dx).bind fun _ => Forward.pure _
  intro g s u vs ctx built pl lev st w d pre
  obtain ⟨items,t,run,rest⟩ := Build.bind_ok built
  obtain ⟨v,z,act,last⟩ := Build.bind_ok rest
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj last)
  have e := ready.forward ctx run
  have step := ctx.expr dx act
  refine (ready.run ctx run (pl.before step) lev st w d pre).bind ?_
  intro callee q hit
  apply At.cases hit
  rintro data ⟨w1,state,keep,prep⟩
  refine (arg.run (ctx.advance e) act pl lev st w1 data state).bind ?_
  rintro val q ⟨pc,w2,state',k',early,safe,raw,read,rep⟩
  exact Observes.pure ⟨pc,w2,state'.change step.dims, keep.trans e.size k',
    (prep.later step k').scalar (env := env) ⟨early,safe,read⟩ rep⟩

theorem Applied.array {n : Dim}
    {a : CdeTop.Call ((Semantics.kernelOperations env).Exp σ) r (.array k :: ps)}
    {b : CdeTop.Call (kernelOperations.Exp σ) r (.array k :: ps)}
    {x : (Semantics.kernelOperations env).Exp σ (.array n (.scalar k))}
    {y : kernelOperations.Exp σ (.array n (.scalar k))}
    (prior : Applied R σ (.array k :: ps) r (@a) (@b))
    (dx : Derives R (.exp σ (.array n (.scalar k))) x y) (arg : Expression R x y) :
    Applied R σ ps r (a x) (b y) := by
  obtain ⟨fn,f,args,rfl,rfl,ready⟩ := prior
  refine ⟨fun st => do return (← fn st) (← x st).toArray,f,
    (do return ((← args).push (← X64Cde.dimension n)).push (← expressionAction y)),rfl,rfl,?_,?_⟩
  · intro g s ctx
    exact (ready.forward ctx).bind fun _ => (Forward.dimension n).bind fun _ =>
      (ctx.expr dx).bind fun _ => Forward.pure _
  intro g s u vs ctx built pl lev st w d pre
  obtain ⟨items,t,run,rest⟩ := Build.bind_ok built
  obtain ⟨l,m,dim,rest⟩ := Build.bind_ok rest
  obtain ⟨v,z,act,last⟩ := Build.bind_ok rest
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj last)
  have e := ready.forward ctx run
  have step := ctx.expr dx act
  have left := pl.before (Forward.dimension n dim |>.trans step)
  refine (ready.run ctx run left lev st w d pre).bind ?_
  intro callee q hit
  apply At.cases hit
  rintro data ⟨w1,state,keep,prep⟩
  obtain ⟨rfl,early,safe,len,held,size⟩ := dimension_ok (ctx.advance e) state dim
  refine (arg.run (ctx.advance e) act pl lev st w1 data state).bind ?_
  rintro val q ⟨pc,w2,state',k',early',safe',raw,read,rep⟩
  have op : Operand g m w1 l len := ⟨early,safe,held⟩
  exact Observes.pure ⟨pc,w2,state'.change step.dims,keep.trans e.size k',
    (prep.later step k').array (ctx.advance (e.trans step)) (op.keep step k') size
      ⟨early',safe',read⟩ rep⟩

theorem Applied.result {a : CdeTop.Call ((Semantics.kernelOperations env).Exp σ) r []}
    {b : CdeTop.Call (kernelOperations.Exp σ) r []} (h : Applied R σ [] r a b) :
    Expression R a b := by
  obtain ⟨fn,f,args,rfl,rfl,ready⟩ := h
  constructor
  intro g s u v ctx built pl lev st w d pre
  change (args >>= Build.call f.name f.signature).run s = _ at built
  obtain ⟨items,t,run,call⟩ := Build.bind_ok built
  have e := ready.forward ctx run
  change Observes _ (fn st >>= fun x => x) _ _
  refine (ready.run ctx run (pl.before (Forward.call _ _ _ call)) lev st w d pre).bind ?_
  intro callee q hit
  apply At.cases hit
  rintro data ⟨w1,state,keep,prep⟩
  refine (call_result (ctx.advance e) state prep call pl).weaken ?_
  exact fun _ _ h => ⟨h.1,h.2.before e keep⟩

end LeanGen.X64.Preservation
