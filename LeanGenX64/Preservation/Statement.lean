import LeanGenX64.Preservation.Context

/-! Composition for open expressions and statements, including actual
substitution of paired Lean values and machine operands at binders. -/

set_option autoImplicit false
namespace LeanGen.X64
namespace Preservation

open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)
open X64Cde (kernelOperations operand expressionAction statementAction resultAction)

variable {env : Dim.Env} {R S : Relation env} {g : World} {s u z : BuildState} {w : Words}
    {σ : Region} {t : Ty} {d : MachineData}

variable {a : (Semantics.kernelOperations env).Exp σ t} {b : kernelOperations.Exp σ t}
    {x : (Semantics.kernelOperations env).Stm σ t} {y : kernelOperations.Stm σ t}

theorem Scope.expr (ctx : Scope g R s) (h : Derives R (.exp σ t) a b) :
    Forward (expressionAction b) := h.interpret Forward.laws ctx.stable

theorem Scope.stm (ctx : Scope g R s) (h : Derives R (.stm σ t) x y) :
    Forward (statementAction y) := h.interpret Forward.laws ctx.stable

theorem Returned.inv {v : Option Slot} {p : t.denoteIn env × σ.denoteIn env}
    (h : Returned g R s u σ t v p d) : Invariant g R s.dimensions σ p.2 d := by
  obtain ⟨w, hw, _⟩ := h
  exact hw.invariant

theorem Invariant.unit {st : σ.denoteIn env} (h : Invariant g R s.dimensions σ st d) :
    Returned g R s u σ .unit none ((), st) d := by
  obtain ⟨w, hw⟩ := h.state (s := s)
  exact ⟨w, hw, rfl⟩

theorem Expression.bound (h : R.exp σ t a b) : Expression R a b := by
  constructor
  intro g s u v ctx built placed lev st w d pre
  obtain ⟨i, slot, eq⟩ := ctx.vars h
  rw [slot] at built
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj built)
  obtain ⟨x, v, rfl, read, safe, raw, held, val⟩ := pre.2.2.1.value h
  rw [slot] at read
  have iv : i = v := congrArg (fun p : Build Slot =>
    ((p.run s).toOption.map Prod.fst).getD default) read
  subst v
  apply Observes.pure
  apply At.intro
  refine ⟨w, pre, fun _ _ => rfl, eq, safe, raw, held, ?_⟩
  cases t with
  | array | member | recordEnd => exact Or.inl val
  | _ => exact val

theorem Statement.unit :
    Statement R ((Semantics.kernelOperations env).unit (σ := σ)) kernelOperations.unit := by
  constructor
  intro g s u v ctx built placed lev st
  have eq : (.ok (none, s) : Except String (Option Slot × BuildState)) = .ok (v, u) := built
  cases eq
  exact Simulates.pure fun _ h => Invariant.unit (s := s) h

theorem Statement.ret [Cde.ByValue t] (e : Expression R a b) :
    Statement R ((Semantics.kernelOperations env).ret a) (kernelOperations.ret b) := by
  constructor
  intro g s u v ctx built placed lev st d hd
  change (do return some (← expressionAction b) : Build (Option Slot)).run s = _ at built
  obtain ⟨slot, z, run, endEq⟩ := Build.bind_ok built
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj endEq)
  obtain ⟨w, hw⟩ := hd.state (s := s)
  refine (e.run ctx run placed (Nat.le_of_eq lev) st w d hw).bind ?_
  intro val q hit
  apply Observes.pure
  obtain ⟨pc, w', state, _, earlier, value⟩ := hit
  exact ⟨pc, w', state, inferInstance, earlier, value⟩

theorem Statement.seq {a : (Semantics.kernelOperations env).Stm σ .unit}
    {b : kernelOperations.Stm σ .unit} (da : Derives R (.stm σ .unit) a b)
    (dx : Derives R (.stm σ t) x y) (first : Statement R a b) (second : Statement R x y) :
    Statement R ((Semantics.kernelOperations env).seq a x) (kernelOperations.seq b y) := by
  constructor
  intro g s u v ctx built placed lev st
  change (statementAction b >>= fun _ => statementAction y).run s = _ at built
  obtain ⟨_, mid, left, right⟩ := Build.bind_ok built
  have e := ctx.stm da left
  have f := ctx.stm dx right
  refine (first.run ctx left (placed.before f) lev st).bind ?_
  rintro ⟨_, next⟩ d hd
  have pre := hd.inv
  rw [← e.dims] at pre
  refine (second.run (ctx.advance e) right placed lev next d pre).weaken ?_
  rintro _ q ⟨pc, w, state, out⟩
  exact ⟨pc, w, state.change e.dims.symm, out⟩


theorem Statement.letL [byValue : Cde.ByValue t] {j : Ty}
    {f : (Semantics.kernelOperations env).Exp σ t → (Semantics.kernelOperations env).Stm σ j}
    {k : kernelOperations.Exp σ t → kernelOperations.Stm σ j}
    (da : Derives R (.exp σ t) a b)
    (df : ∀ {i l}, Derives (R.bind i l) (.stm σ j) (f i) (k l))
    (expr : Expression R a b)
    (body : ∀ {i l}, Statement (R.bind i l) (f i) (k l)) :
    Statement R ((Semantics.kernelOperations env).letL a f) (kernelOperations.letL b k) := by
  constructor
  intro g s u v ctx built placed lev st d hd
  change (expressionAction b >>= fun i => statementAction (k (operand i))).run s = _ at built
  obtain ⟨i, mid, eval, cont⟩ := Build.bind_ok built
  have e := ctx.expr da eval
  have form := df (i := fun _ => .error .outOfBounds) (l := operand i)
  have fwd : Forward (statementAction (k (operand i))) :=
    form.interpret Forward.laws (ctx.stable.bind (Forward.pure i))
  obtain ⟨w, hw⟩ := hd.state (s := s)
  refine (expr.run ctx eval (placed.before (fwd cont)) (Nat.le_of_eq lev) st w d hw).bind ?_
  intro val q hit
  apply At.cases hit
  rintro d' ⟨w', ⟨inside, storage, binds, dims, stack⟩, _, earlier, safe, raw, held, value⟩
  have rep : Raw env g t val raw := by cases byValue <;> exact value
  have localScope := (ctx.advance e).bind (σ := σ) (t := t) (x := val) earlier
  rw [← e.dims] at dims
  refine ((body (i := fun _ => .ok val) (l := operand i)).run localScope cont placed lev st d'
    ⟨inside, w', storage, binds.bind safe held rep, dims, stack⟩).weaken ?_
  rintro res q' ⟨pc, w'', ⟨ins, stored, bs, ds, active⟩, out⟩
  rw [e.dims] at ds
  exact ⟨pc, w'', ⟨ins, stored, bs.drop, ds, active⟩, out⟩

theorem Reaches.run {m : Image} {k : Nat} {post : MachineState → Prop}
    (proof : Reaches m.program g.c.frame post k d.regs d.status w)
    (inside : g.c.inside d) (mem : g.c.storage w d) :
    Eventually m.step post (m.atPC k d) := by
  have clear := inside.2.2.2.2
  obtain ⟨r,z,flags,df,memory⟩ := d
  change df = false at clear
  subst df
  exact m.lift (proof z memory mem)

theorem read_flags {st : σ.denoteIn env} {v : Slot} {val : t.denoteIn env} :
    Flags (Read g R s u σ t st w v val) := by
  rintro d ⟨w,pre,k⟩ f
  exact ⟨w,pre,k⟩

theorem State.writeAcc {st : σ.denoteIn env} (pre : State g R s σ st w d) (v : UInt64) :
    State g R s σ st w {d with regs := {d.regs with rax := v}} :=
  ⟨⟨pre.1.1, pre.1.2⟩, pre.2⟩

theorem read_flag {g : World} {s u start mid : BuildState} {σ : Region} {st : σ.denoteIn env}
    {before : Words} {v : Slot} {val : Bool}
    (built : (Build.load .lhs v).run s = .ok ((), u)) (placed : Loaded g.image g.origin u) :
    Simulates g.image g.origin s u (.ok ())
      (Read g R start mid σ .bool st before v val)
      (fun _ d => Read g R start mid σ .bool st before v val d ∧ flag val d) := by
  intro d hd
  obtain ⟨w, pre, kept, earlier, safe, raw, held, bits⟩ := hd
  apply Reaches.run (w := w) _ pre.1 pre.2.1
  apply load_exec built placed pre.1.2.1 held
  intro z mem hm
  have active := pre.writeAcc raw
  apply Eventually.done
  apply At.intro
  refine ⟨⟨w, ⟨⟨⟨w, hm⟩, pre.1.2.1, pre.1.2.2.1, pre.1.2.2.2.1, rfl⟩, hm, active.2.2⟩, kept, earlier,
    safe, raw, held, bits⟩, ?_⟩
  change raw = 0 ↔ val = false
  change raw = if val then 1 else 0 at bits
  rw [bits]
  cases val <;> decide


variable {guard : (Semantics.kernelOperations env).Exp σ .bool} {p : kernelOperations.Exp σ .bool}
    {yes no : (Semantics.kernelOperations env).Stm σ .unit} {y' n' : kernelOperations.Stm σ .unit}

theorem Statement.discard {a : (Semantics.kernelOperations env).Stm σ .unit}
    {b : kernelOperations.Stm σ .unit}
    (proof : Statement R a b) (ctx : Scope g R s)
    (built : (Functor.discard (statementAction b)).run s = .ok ((), u))
    (placed : Placed g u) (lev : depth σ = g.level) (st : σ.denoteIn env) :
    Simulates g.image g.origin s u (a st) (Invariant g R s.dimensions σ st)
      (fun res => Invariant g R s.dimensions σ res.2) := by
  change (((fun _ => PUnit.unit) <$> statementAction b : Build Unit).run s) = _ at built
  rw [← bind_pure_comp] at built
  obtain ⟨v, _, run, eq⟩ := Build.bind_ok built
  obtain rfl := (Prod.mk.inj (Except.ok.inj eq)).2
  exact (proof.run ctx run placed lev st).weaken (fun _ _ h => h.inv)

theorem Statement.if_ (dg : Derives R (.exp σ .bool) guard p)
    (dy : Derives R (.stm σ .unit) yes y') (dn : Derives R (.stm σ .unit) no n')
    (test : Expression R guard p) (take : Statement R yes y') (skip : Statement R no n') :
    Statement R ((Semantics.kernelOperations env).if_ guard yes no)
      (kernelOperations.if_ p y' n') := by
  constructor
  intro g s u v ctx built placed lev st d hd
  let left := Functor.discard (statementAction y')
  let right := Functor.discard (statementAction n')
  change (do
    Build.ifThenElse (← expressionAction p) left right
    return none : Build (Option Slot)).run s = _ at built
  obtain ⟨slot, mid, guardRun, afterTest⟩ := Build.bind_ok built
  obtain ⟨_, resultState, branches, endEq⟩ := Build.bind_ok afterTest
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj endEq)
  have fwd := ctx.expr dg guardRun
  have lf := (ctx.stm dy).discard
  have rf := (ctx.stm dn).discard
  have e := Forward.ite (Forward.load _ _) lf rf branches
  obtain ⟨w, hw⟩ := hd.state (s := s)
  refine (test.run ctx guardRun (placed.before e) (Nat.le_of_eq lev) st w d hw).bind ?_
  intro val q hit
  apply At.cases hit
  intro data read
  let res := fun b : Bool => if b then yes st else no st
  refine if_simulates (val := val) (I := Read g R s mid σ .bool st w slot val) res branches
    placed.1 lf rf (Forward.load ..) (fun run placed => read_flag run placed) read_flags ?_ data read
  intro a z run scope load size
  intro data pre
  obtain ⟨w', state, _⟩ := pre
  have before := fwd.trans scope
  have valid := ctx.advance before
  have place : Placed g z := ⟨load, Nat.le_trans size placed.2⟩
  have ready := (state.change before.dims).invariant
  have done : ∀ (r : Unit × σ.denoteIn env) d, Invariant g R a.dimensions σ r.2 d →
      Returned g R s resultState σ .unit none r d := by
    intro r d h
    rw [before.dims] at h
    exact Invariant.unit (s := s) h
  cases val
  · exact (skip.discard valid run place lev st).weaken done _ ready
  · exact (take.discard valid run place lev st).weaken done _ ready

theorem Statement.while_ (dg : Derives R (.exp σ .bool) guard p)
    (dy : Derives R (.stm σ .unit) yes y')
    (test : Expression R guard p) (work : Statement R yes y') :
    Statement R ((Semantics.kernelOperations env).while_ guard yes)
      (kernelOperations.while_ p y') := by
  constructor
  intro g s u v ctx built placed lev st
  let body := Functor.discard (statementAction y')
  change (do
    Build.loop (expressionAction p) body
    return none : Build (Option Slot)).run s = _ at built
  obtain ⟨_, _, code, endEq⟩ := Build.bind_ok built
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj endEq)
  have gf : Forward (testAndLoad (expressionAction p)) :=
    (ctx.expr dg).bind (fun _ => Forward.load ..)
  have bf := (ctx.stm dy).discard
  refine (loop_simulates (test := guard) (work := yes) (I := Invariant g R s.dimensions σ)
    code placed.1 gf bf ?_ ?_ (fun _ _ h _ => h) st).weaken (fun _ _ h => Invariant.unit (s := s) h)
  · intro a z run scope load size current d hd
    unfold testAndLoad at run
    obtain ⟨slot, mid, guardRun, read⟩ := Build.bind_ok run
    have place : Placed g z := ⟨load, Nat.le_trans size placed.2⟩
    obtain ⟨w, hw⟩ := hd.state (s := s)
    have value := test.run (ctx.advance scope) guardRun (place.before (Forward.load _ _ read))
      (Nat.le_of_eq lev) current w d (hw.change scope.dims)
    apply value.after
    intro b q hit
    apply At.cases hit
    intro data flagData
    refine eventually_weaken _ _ _ _ ?_ (read_flag read load data flagData)
    rintro q' ⟨pc, ⟨_, state, _⟩, flag⟩
    exact ⟨pc, (state.change scope.dims.symm).invariant, flag⟩
  · intro a z run scope load size current
    rw [← scope.dims]
    exact work.discard (ctx.advance scope) run ⟨load, Nat.le_trans size placed.2⟩ lev current

end Preservation
end LeanGen.X64
