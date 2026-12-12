import LeanGen.Kraken.Preservation.Evaluate

/-! Finite indices and checked subtraction. -/

set_option autoImplicit false
namespace LeanGen.AArch64
namespace Preservation

open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)
open AArch64Cde (kernelOperations operand expressionAction statementAction resultAction)

variable {env : Dim.Env} {R S : Relation env} {g : World} {s u z : BuildState} {w : Words}
    {σ : Region} {t : Ty} {d : MachineData}

variable {st : σ.denoteIn env} {w' : Words} {v : Slot} {raw : UInt64}
    {act : Build Slot} {res : Except Semantics.Fault (t.denoteIn env)}

theorem Operand.flag {b : Bool} (o : Operand g s w v raw) (rep : Raw env g .bool b raw) :
    Operand g s w v (bit b) := (show raw = bit b from rep) ▸ o

theorem Evaluates.dim (n : Dim) :
    Evaluates g R s w st .index (AArch64Cde.dimension n) (.ok (n.eval env)) := by
  constructor
  intro a z out w0 e k ctx built placed d pre
  obtain ⟨rfl, early, safe, bits, read, val⟩ := dimension_ok (n := n) ctx pre built
  exact Observes.pure (At.intro (pre.operand early safe read val))

theorem Expression.checkFin {n : Dim} {a : (Semantics.kernelOperations env).Exp σ .index}
    {b : kernelOperations.Exp σ .index}
    (da : Derives R (.exp σ .index) a b) (e : Expression R a b) :
    Expression R ((Semantics.kernelOperations env).checkFin n a) (kernelOperations.checkFin n b) := by
  refine Expression.of_eval (act := do
      let i ← expressionAction b
      let limit ← AArch64Cde.dimension n
      Build.check (← Build.cmp .size .CC i limit)
      pure i) rfl ?_
  intro g s w st ctx lev
  change Evaluates g R s w st (.fin n) _ (do
    let j ← a st
    if h : j < n.eval env then return ⟨j,h⟩ else throw .outOfBounds)
  have tail (i p : Slot) := (Forward.check (p := p) (Forward.load ..)).bind fun _ => Forward.pure i
  have cmp (i lim : Slot) := (Forward.cmp .size .CC i lim).bind (tail i)
  refine (e.eval lev).bind (ctx.expr da) (fun i => (Forward.dimension n).bind (cmp i)) ?_
  intro u w1 i x j f k idx val
  change x.toNat = j at val
  subst j
  refine (Evaluates.dim n).let_ (Forward.dimension _) (cmp i) ?_
  intro z w2 lim y f' k' limit same
  have bound : y.toNat = n.eval env := same
  refine (Evaluates.cmp .CC (idx.keep f' k') limit
    (test := decide (x.toNat < n.eval env)) (by rw [cmp_cc, bound])).let_
    (Forward.cmp ..) (tail i) ?_
  intro q w3 p flag f'' k'' ok bits
  have test := ok.flag bits
  by_cases h : x.toNat < n.eval env
  · rw [dite_eq_left h]
    simp only [decide_eq_true h] at test
    exact Evaluates.check (env := env) (t := .fin n) (b := true) test (Forward.pure _) (res := .ok ⟨_,h⟩)
      fun _ => Evaluates.operand ((idx.keep f' k').keep f'' k'') rfl
  · rw [dite_eq_right h]
    simp only [decide_eq_false h] at test
    exact Evaluates.check (env := env) (t := .fin n) (b := false) test (Forward.pure _) (res := .error .outOfBounds)
      (by simp)

theorem sub_word {x y : UInt64} (h : x.toNat ≤ y.toNat) :
    (binResult .size .sub y x).toNat = y.toNat - x.toNat := by
  change (binResult .size .sub y x).toBitVec.toNat = _
  rw [size_bin, binary, BitVec.toNat_sub_of_le h]
  rfl

theorem Expression.distance {a x : (Semantics.kernelOperations env).Exp σ .index}
    {b y : kernelOperations.Exp σ .index}
    (da : Derives R (.exp σ .index) a b) (dx : Derives R (.exp σ .index) x y)
    (left : Expression R a b) (right : Expression R x y) :
    Expression R ((Semantics.kernelOperations env).sizeOps.distance a x)
      (kernelOperations.sizeOps.distance b y) := by
  refine Expression.of_eval (act := do
    let i ← expressionAction b
    let j ← expressionAction y
    Build.check (← Build.cmp .size .LS i j)
    Build.bin .size .sub j i) rfl ?_
  intro g s w st ctx lev
  change Evaluates _ _ _ _ _ _ _ (do
    let lo ← a st
    let hi ← x st
    if lo ≤ hi then return hi - lo else throw .outOfBounds)
  have tail (i j p : Slot) := (Forward.check (p := p) (Forward.load ..)).bind fun _ =>
    Forward.bin .size .sub j i
  have cmp (i j : Slot) := (Forward.cmp .size .LS i j).bind (tail i j)
  refine (left.eval lev).bind (ctx.expr da) (fun i => (ctx.expr dx).bind (cmp i)) ?_
  intro u w1 i l lo e k fst val
  refine (right.eval lev).bind (ctx.expr dx) (cmp i) ?_
  intro z w2 j r hi f h snd val'
  change l.toNat = lo at val
  change r.toNat = hi at val'
  subst lo hi
  refine (Evaluates.cmp .LS (fst.keep f h) snd (cmp_ls _ _ _)).let_ (Forward.cmp ..) (tail i j) ?_
  intro q w3 p flag m n ok bits
  suffices Evaluates g R q w3 st .index (do Build.check p; Build.bin .size .sub j i)
      (if decide (l.toNat ≤ r.toNat) then .ok (r.toNat - l.toNat) else .error .outOfBounds)
      by simpa only [decide_eq_true_eq] using! this
  refine Evaluates.check (ok.flag bits) (Forward.bin ..) ?_
  intro check
  exact Evaluates.bin .sub (snd.keep m n) ((fst.keep f h).keep m n) (sub_word (of_decide_eq_true check))


end Preservation
end LeanGen.AArch64
