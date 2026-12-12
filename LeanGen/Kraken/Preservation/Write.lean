import LeanGen.Kraken.Preservation.Subscript

/-! Writing through pointers and array aliases while preserving the other live values. -/

set_option autoImplicit false
namespace LeanGen.AArch64
namespace Preservation

open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)
open KrakenCde (kernelOperations operand expressionAction statementAction resultAction)

variable {env : Dim.Env} {R S : Relation env} {g : World} {s u z : BuildState} {w : Words}
    {σ : Region} {t : Ty} {d : MachineData}

variable {st : σ.denoteIn env} {w' : Words} {off n : Nat} {x : t.denoteIn env}
    {dim : Dim} {xs : (Ty.array dim t).denoteIn env}

variable {p i : Slot} {raw : UInt64} {r : Region}

theorem Holds.protected_word {addr : UInt64}
    (h : Holds g.c w p addr) (safe : Protected g p)
    (keep : ∀ i, ¬g.mutableWord i → w' i = w i) : Holds g.c w' p addr := by
  cases h with
  | lit fit => exact .lit fit
  | addr => exact .addr
  | @slot i hi =>
    change ¬g.mutableWord (i*8/8) at safe
    simp at safe
    rw [← keep i safe]
    exact .slot hi

theorem State.mutated {d' : MachineData} {newState : σ.denoteIn env}
    (h : State g R s σ st w d) (keep : ∀ i, ¬g.mutableWord i → w' i = w i)
    (inside : g.c.inside d') (store : g.c.storage w' d') (stack : Active env g w' σ newState) :
    State g R s σ newState w' d' := by
  refine ⟨inside,store,⟨?_, h.2.2.1.closed⟩, ?_, stack⟩
  · intro σ t a b bound
    obtain ⟨x, i, eq, slot, safe, bits, read, val⟩ := h.2.2.1.value bound
    exact ⟨x,i,eq,slot,safe,bits,read.protected_word safe keep,val⟩
  · intro i v found
    obtain ⟨safe,bits,read,val⟩ := h.2.2.2.1 i v found
    exact ⟨safe,bits,read.protected_word safe keep,val⟩

theorem LocationPath.write [Cde.ByValue t] (loc : LocationPath env σ t)
    (state : State g R s σ st w d)
    (ptr : Holds g.c w p (g.c.sp + (loc.offset g).toUInt64))
    (src : Holds g.c w i raw) (val : Raw env g t x raw)
    (run : (Build.store (nativeType t) p i).run u = .ok ((),z)) (pl : Placed g z) :
    Eventually g.image.step (At g.image g.origin z (Invariant g R s.dimensions σ (loc.location.set x st)))
      (g.image.atPC (pos g.origin u) d) := by
  have res := (loc.resident state.2.2.2.2).1
  obtain ⟨eq, ty⟩ := byValue_layout (t := t) (env := env)
  have align := res.aligned
  have fits := res.fits
  have width := leaf_width res.base
  rw [eq] at fits
  rw [ty] at align width
  have pos := width.pos
  have room : loc.offset g / 8 < g.c.capacity := by omega
  have owned : g.mutableWord (loc.offset g/8) := res.owned 0 (eq.symm ▸ pos)
  refine eventually_weaken _ _ _ _ ?_ (write_exec ptr src width align room run pl state.1 state.2.1)
  rintro q ⟨pc,inside,store⟩
  refine ⟨pc, (state.mutated ?_ inside store (loc.replace state.2.2.2.2 ?_ ?_)).invariant⟩
  · intro j h
    exact patch_same (by intro eq; subst j; contradiction)
  · exact stored_value.mpr ⟨_,val,patch_here _ _ (width.fit align)⟩
  · rw [eq]
    exact patch_outside _ _ (width.fit align)

theorem Statement.store [Cde.ByValue t] {path : Cde.Suffix r σ}
    {a : (Semantics.kernelOperations env).Exp σ (.ptr t r)} {b : kernelOperations.Exp σ (.ptr t r)}
    {x : (Semantics.kernelOperations env).Exp σ t} {y : kernelOperations.Exp σ t}
    (da : Derives R (.exp σ (.ptr t r)) a b) (dx : Derives R (.exp σ t) x y)
    (pointer : Expression R a b) (value : Expression R x y) :
    Statement R (@(Semantics.kernelOperations env).store _ _ _ path _ a x)
      (@kernelOperations.store _ _ _ path _ b y) := by
  constructor
  intro g s u out ctx built placed lev st d hd
  change (do
    let dest ← expressionAction b
    Build.store (nativeType t) dest (← expressionAction y)
    return none : Build (Option Slot)).run s = _ at built
  obtain ⟨p,m,eval,rest⟩ := Build.bind_ok built
  obtain ⟨v,n,comp,tail⟩ := Build.bind_ok rest
  obtain ⟨_,z,run,finish⟩ := Build.bind_ok tail
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj finish)
  have e := ctx.expr da eval
  have f := ctx.expr dx comp
  have pl := placed.before (Forward.store _ _ _ run)
  obtain ⟨w,pre⟩ := hd.state (s := s)
  refine (pointer.run ctx eval (pl.before f) (Nat.le_of_eq lev) st w d pre).bind ?_
  intro loc q hit
  apply At.cases hit
  rintro data ⟨w1,state,_,early,_,bits,read,rep⟩
  obtain ⟨dest,eq,rfl⟩ := rep.raw.lvalue path
  refine (value.run (ctx.advance e) comp pl (Nat.le_of_eq lev) st w1 data (state.change e.dims)).bind ?_
  intro val r hr
  apply At.cases hr
  rintro data' ⟨w2,valid,keep,_,_,raw,src,h⟩
  refine eventually_weaken _ _ _ _ ?_ (dest.write (valid.change e.dims.symm)
    (read.kept early keep) src h.raw run placed)
  rintro q ⟨pc,inv⟩
  rw [← eq] at inv
  exact ⟨pc, inv.unit (s := s)⟩

theorem Statement.arraySet [Cde.ByValue t] {path : Cde.Suffix r σ}
    {a : (Semantics.kernelOperations env).Exp σ (.ptr (.array dim t) r)}
    {b : kernelOperations.Exp σ (.ptr (.array dim t) r)}
    {i : (Semantics.kernelOperations env).Exp σ (.fin dim)} {j : kernelOperations.Exp σ (.fin dim)}
    {x : (Semantics.kernelOperations env).Exp σ t} {y : kernelOperations.Exp σ t}
    (da : Derives R (.exp σ (.ptr (.array dim t) r)) a b)
    (di : Derives R (.exp σ (.fin dim)) i j) (dx : Derives R (.exp σ t) x y)
    (left : Expression R a b) (idx : Expression R i j) (value : Expression R x y) :
    Statement R ((Semantics.kernelOperations env).arraySet ⟨r,path,a⟩ i x)
      (kernelOperations.arraySet ⟨r,path,b⟩ j y) :=
  Statement.store (path := path) (.elementAddr da di) dx (left.elementAddr da di idx) value


end Preservation
end LeanGen.AArch64
