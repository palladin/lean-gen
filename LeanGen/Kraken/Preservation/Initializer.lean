import LeanGen.Kraken.Preservation.Flat

/-! Left-to-right evaluation of initializer trees, including failures at any depth. -/

set_option autoImplicit false
namespace LeanGen.AArch64
namespace Preservation

open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)
open AArch64Cde (kernelOperations operand expressionAction statementAction resultAction)

variable {env : Dim.Env} {R S : Relation env} {g : World} {s u z : BuildState} {w : Words}
    {σ : Region} {t : Ty} {d : MachineData}

variable {st : σ.denoteIn env} {w' : Words} {off n : Nat} {x : t.denoteIn env}
    {dim : Dim} {xs : (Ty.array dim t).denoteIn env}

abbrev SourceInit (env : Dim.Env) (σ : Region) (t : Ty) :=
  Cde.Initializer ((Semantics.kernelOperations env).Exp σ) t
abbrev TargetInit (σ : Region) (t : Ty) := Cde.Initializer (kernelOperations.Exp σ) t

structure Initializer {env : Dim.Env} (R : Relation env) {σ : Region} {t : Ty}
    (a : SourceInit env σ t) (b : TargetInit σ t) : Prop where
  forward : ∀ {g s}, Scope g R s → Forward (AArch64Cde.flatten b)
  run : ∀ {g s u vs}, Scope g R s → (AArch64Cde.flatten b).run s = .ok (vs,u) →
    Placed g u → depth σ ≤ g.level → ∀ st w,
    Simulates g.image g.origin s u (Semantics.evalInitializer (env := env) (memory := Unit) st a)
      (State g R s σ st w) (fun x d => ∃ w', State g R s σ st w' d ∧ Kept s w w' ∧ Flat env g u w' t x vs)

theorem Initializer.value [Cde.ByValue t]
    {a : (Semantics.kernelOperations env).Exp σ t} {b : kernelOperations.Exp σ t}
    (da : Derives R (.exp σ t) a b) (initial : Expression R a b) :
    Initializer R (σ := σ) (.value a) (.value b) := by
  constructor
  · intro g s ctx
    rw [AArch64Cde.flatten, Native.Generator.flatten]
    exact (ctx.expr da).bind fun _ => Forward.pure _
  intro g s u vs ctx built pl lev st w
  rw [AArch64Cde.flatten, Native.Generator.flatten] at built
  obtain ⟨i,z,run,eq⟩ := Build.bind_ok built
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj eq)
  rw [Semantics.evalInitializer]
  refine (initial.run ctx run pl lev st w).weaken ?_
  rintro x d ⟨w',state,keep,early,_,raw,read,rep⟩
  exact ⟨w',state,keep,.value early read rep.raw⟩

theorem Initializer.last {name : String} [Cde.FieldType t] {a : SourceInit env σ t} {b : TargetInit σ t}
    (h : Initializer R a b) : Initializer R (.last (name := name) a) (.last b) := by
  constructor
  · intro g s ctx
    rw [AArch64Cde.flatten, Native.Generator.flatten]
    exact h.forward ctx
  intro g s u vs ctx built pl lev st w
  rw [AArch64Cde.flatten, Native.Generator.flatten] at built
  rw [Semantics.evalInitializer]
  intro d pre
  refine (h.run ctx built pl lev st w d pre).bind ?_
  rintro x q ⟨pc,w1,state,keep,ready⟩
  exact Observes.pure ⟨pc,w1,state,keep,ready.last⟩

theorem Initializer.cons {name next : String} {head rest : Ty} [Cde.FieldType t]
    {a : SourceInit env σ t} {b : TargetInit σ t}
    {x : SourceInit env σ (.member next head rest)} {y : TargetInit σ (.member next head rest)}
    (l : Initializer R a b) (r : Initializer R x y) :
    Initializer R (.cons (name := name) a x) (.cons b y) := by
  constructor
  · intro g s ctx
    rw [AArch64Cde.flatten, Native.Generator.flatten]
    exact (l.forward ctx).bind fun _ => (r.forward ctx).bind fun _ => Forward.pure _
  intro g s u vs ctx built pl lev st w
  rw [AArch64Cde.flatten, Native.Generator.flatten] at built
  obtain ⟨left,m,run,tail⟩ := Build.bind_ok built
  obtain ⟨right,z,run',eq⟩ := Build.bind_ok tail
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj eq)
  have e := l.forward ctx run
  have f := r.forward ctx run'
  rw [Semantics.evalInitializer]
  intro d pre
  refine (l.run ctx run (pl.before f) lev st w d pre).bind ?_
  intro v q hit
  apply At.cases hit
  rintro data ⟨w1,state,keep,prior⟩
  refine (r.run (ctx.advance e) run' pl lev st w1 data (state.change e.dims)).bind ?_
  rintro vals out ⟨pc,w2,valid,k,ready⟩
  exact Observes.pure ⟨pc,w2,valid.change e.dims.symm,keep.trans e.size k,(prior.keep f k).cons ready⟩

theorem Initializer.vector {a : Fin n → SourceInit env σ t} {b : Fin n → TargetInit σ t}
    (each : ∀ i, Initializer R (a i) (b i)) {vs : Vector (Array Slot) n}
    (ctx : Scope g R s)
    (built : (Vector.ofFnM fun i => AArch64Cde.flatten (b i)).run s = .ok (vs,u))
    (pl : Placed g u) (lev : depth σ ≤ g.level) :
    Simulates g.image g.origin s u
      (Vector.ofFnM fun i => Semantics.evalInitializer (env := env) (memory := Unit) st (a i))
      (State g R s σ st w)
      (fun xs d => ∃ w', State g R s σ st w' d ∧ Kept s w w' ∧
        ∀ i : Fin n, Flat env g u w' t xs[i] vs[i]) := by
  induction n generalizing s u w with
  | zero =>
    rw [Vector.ofFnM_zero] at built
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj built)
    rw [Vector.ofFnM_zero]
    exact Simulates.pure fun _ h => ⟨w,h,.refl _ _,fun i => i.elim0⟩
  | succ n ih =>
    rw [Vector.ofFnM_succ] at built
    obtain ⟨prefixSlots,m,prefixRun,tail⟩ := Build.bind_ok built
    obtain ⟨lastSlots,z,lastRun,eq⟩ := Build.bind_ok tail
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj eq)
    have e := Forward.ofFn (f := fun i : Fin n => AArch64Cde.flatten (b i.castSucc))
      (fun i => (each _).forward ctx) prefixRun
    have h := (each (Fin.last n)).forward ctx lastRun
    rw [Vector.ofFnM_succ]
    intro d pre
    refine (ih (a := fun i => a i.castSucc) (b := fun i => b i.castSucc)
      (fun i => each _) ctx prefixRun (pl.before h) d pre).bind ?_
    intro xs q hit
    apply At.cases hit
    rintro data ⟨w1,state,keep,prior⟩
    refine ((each (Fin.last n)).run (ctx.advance e) lastRun pl lev st w1 data
      (state.change e.dims)).bind ?_
    rintro x r ⟨pc,w2,valid,k,last⟩
    refine Observes.pure ⟨pc,w2,valid.change e.dims.symm,keep.trans e.size k,?_⟩
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using last
    · simpa using (prior j).keep h k

theorem Initializer.array {a : Fin (n+1) → SourceInit env σ t} {b : Fin (n+1) → TargetInit σ t}
    (each : ∀ i, Initializer R (a i) (b i)) : Initializer R (.array a) (.array b) := by
  constructor
  · intro g s ctx
    rw [AArch64Cde.flatten, Native.Generator.flatten]
    exact (Forward.ofFn (fun i => (each i).forward ctx)).bind fun _ => Forward.pure _
  intro g s u vs ctx built pl lev st w
  rw [AArch64Cde.flatten, Native.Generator.flatten] at built
  obtain ⟨rows,z,run,eq⟩ := Build.bind_ok built
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj eq)
  rw [Semantics.evalInitializer]
  refine (Initializer.vector (st := st) (w := w) each ctx run pl lev).weaken ?_
  rintro x d ⟨w',state,keep,ready⟩
  exact ⟨w',state,keep,flattenRows x rows ready⟩


end Preservation
end LeanGen.AArch64
