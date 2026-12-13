import LeanGen.Kraken.Preservation.Resident

/-! Reading local values and borrowing local array contents. -/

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

variable {p : Slot} {raw : UInt64} {r : Region}

theorem read_value [h : Cde.ByValue t] (p : Slot) :
    AArch64Cde.read t p = Build.read (nativeType t) p := by cases h <;> rfl

theorem Resident.contents (res : Resident env g w (.array dim t) xs off) :
    Contents env g w (.array dim t) xs (g.c.address off) :=
  .inr ⟨off, rfl, res.aligned, res.fits, res.owned, res.base.element, res.stored⟩

theorem Resident.read (ctx : Scope g R s) (res : Resident env g w t x off)
    (ptr : Operand g s w p (g.c.address off)) :
    Evaluates g R s w st t (AArch64Cde.read t p) (.ok x) := by
  by_cases val : Cde.ByValue t
  · rw [read_value]
    obtain ⟨bits, rep, enc⟩ := stored_value.mp res.stored
    have width := leaf_width res.base
    obtain ⟨size, ty⟩ := byValue_layout (t := t) (env := env)
    have align := res.aligned
    have fits := res.fits
    rw [size] at fits
    rw [ty] at width align
    have pos := width.pos
    have owned : g.mutableWord (off/8) := res.owned 0 (size.symm ▸ pos)
    refine Evaluates.make rep ?_
    intro u w1 e k scope out z
    refine produces_read scope (ptr.keep e k).2.2 rep.admissible ?_
    intro m hm
    rw [(range_access fits pos (width.fit align) hm).1]
    unfold localBytes
    rw [k _ (ctx.allocated owned), show ((w (off/8)).toBytes.drop (off%8)).take _ = _ from enc]
  · have aggregate : AArch64Cde.read t p = pure p := by
      cases res.base with
      | array | member | recordEnd => rfl
      | _ => exact (val inferInstance).elim
    rw [aggregate]
    constructor
    intro a z out w1 e k scope run pl d pre
    have eq : (.ok (p,a) : Except String (Slot × BuildState)) = .ok (out,z) := run
    cases eq
    obtain ⟨early,safe,held⟩ := ptr.keep e k
    refine Observes.pure (At.intro ⟨w1,pre,.refl _ _,early,safe,_,held,?_⟩)
    cases res.base with
    | array => exact (res.kept ctx k).contents
    | member => exact .inr ⟨off, rfl, (res.kept ctx k).stored⟩
    | recordEnd => exact .inr ⟨off, rfl⟩
    | _ => exact (val inferInstance).elim

theorem Raw.lvalue {loc : Cde.Location (r.denoteIn env) (t.denoteIn env)}
    (path : Cde.Suffix r σ) (rep : Raw env g (.ptr t r) loc raw) :
    ∃ p : LocationPath env σ t, path.location (types := .ofEnv env) loc = p.location ∧
      let a := p.address g.slots
      raw = g.c.address a.allocation + a.displacement.toUInt64 := by
  obtain ⟨_, _, p, rfl, addr⟩ := rep
  refine ⟨p.lift path, (p.lift_location path).symm, ?_⟩
  rw [LocationPath.lift_address]
  exact addr _ (fun _ _ => rfl)

theorem Expression.load {path : Cde.Suffix r σ}
    {a : (Semantics.kernelOperations env).Exp σ (.ptr t r)}
    {b : kernelOperations.Exp σ (.ptr t r)}
    (da : Derives R (.exp σ (.ptr t r)) a b) (e : Expression R a b) :
    Expression R (@(Semantics.kernelOperations env).load _ _ _ path a)
      (@kernelOperations.load _ _ _ path b) := by
  refine Expression.of_eval (act := do AArch64Cde.read t (← expressionAction b)) rfl ?_
  intro g s w st ctx lev
  change Evaluates g R s w st t _ (do return (path.location (types := .ofEnv env) (← a st)).get st)
  refine (e.eval lev).bind (ctx.expr da) (fun _ => Forward.readAt ..) ?_
  intro u w1 v bits loc f k ptr val
  obtain ⟨p, eq, rfl⟩ := val.lvalue path
  rw [eq]
  constructor
  intro m z out w2 l h scope run pl data pre
  have res := (LocationPath.resident p pre.2.2.2.2).1
  rw [LocationPath.physical p pre.2.2.2.2] at ptr
  exact (res.read scope (ptr.keep l h)).run (.refl _) (.refl _ _) scope run pl data pre


end Preservation
end LeanGen.AArch64
