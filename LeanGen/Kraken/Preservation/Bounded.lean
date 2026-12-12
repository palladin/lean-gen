import LeanGen.Kraken.Preservation.Limit

/-! Bounded addition and multiplication. Overflow is handled before arithmetic can wrap. -/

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

variable {i j l : Slot} {x y z' : UInt64}

def boundedResult (n limit : Nat) : Cde.SizeOverflow → Except Semantics.Fault Nat
  | .reject => if n ≤ limit then .ok n else .error .outOfBounds
  | .clamp => .ok (min n limit)

theorem Evaluates.bounded (mul : Bool) (policy : Cde.SizeOverflow)
    (a : Operand g s w i x) (b : Operand g s w j y) (lim : Operand g s w l z') :
    Evaluates g R s w st .index (AArch64Cde.bounded mul i j l policy)
      (boundedResult (value mul x.toNat y.toNat) z'.toNat policy) := by
  let op : Build.Binary := if mul then .mul else .add
  let n := value mul x.toNat y.toNat
  let compute := Build.bin .size op i j
  let tail := fun p => match policy with
    | .clamp => Build.choose p compute (pure l)
    | .reject => do Build.check p; compute
  have fw : ∀ p, Forward (tail p) := by
    intro p
    unfold tail
    split
    · exact Forward.choose (Forward.bin ..) (Forward.pure _)
    · exact (Forward.check (Forward.load ..)).bind fun _ => Forward.bin ..
  have code : AArch64Cde.bounded mul i j l policy = (Preservation.fits mul i j l >>= tail) := by
    cases mul <;> cases policy <;> simp [AArch64Cde.bounded, Native.Generator.bounded, condition, Preservation.fits, tail, compute, op, bind_assoc]
  rw [code]
  refine (Evaluates.fits mul a b lim).let_ (Forward.fits ..) fw ?_
  intro m w' p r e k ok h
  have flag : Operand g m w' p (bit (decide (n ≤ z'.toNat))) := ok.flag h
  have small : n ≤ z'.toNat → Evaluates g R m w' st .index compute (.ok n) := by
    intro fits
    have lt := Nat.lt_of_le_of_lt fits (show z'.toNat < 2 ^ 64 from z'.toNat_lt_size)
    refine Evaluates.bin op (a.keep e k) (b.keep e k) ?_
    change (binResult .size op x y).toBitVec.toNat = _
    rw [size_bin]
    unfold op n value
    unfold n value at lt
    cases mul
    · exact (BitVec.toNat_add x.toBitVec y.toBitVec).trans (Nat.mod_eq_of_lt lt)
    · exact (BitVec.toNat_mul x.toBitVec y.toBitVec).trans (Nat.mod_eq_of_lt lt)
  unfold tail
  cases policy
  · change Evaluates g R m w' st .index (do Build.check p; compute)
      (if n ≤ z'.toNat then .ok n else .error .outOfBounds)
    have h := Evaluates.check flag (Forward.bin .size op i j)
      (fun h => small (of_decide_eq_true h))
    simpa only [decide_eq_true_eq] using h
  · change Evaluates g R m w' st .index (Build.choose p compute (pure l)) (.ok (min n z'.toNat))
    refine Evaluates.choose flag (Forward.bin ..) (Forward.pure _) ?_
    by_cases h : n ≤ z'.toNat
    · rw [Nat.min_eq_left h, ite_eq_left (decide_eq_true h)]
      exact small h
    · rw [Nat.min_eq_right (by omega), ite_eq_right (by simp [h])]
      exact Evaluates.operand (lim.keep e k) rfl

variable {a b c : (Semantics.kernelOperations env).Exp σ .index}
    {x y z : kernelOperations.Exp σ .index} {policy : Cde.SizeOverflow}

theorem Expression.bounded (mul : Bool) (da : Derives R (.exp σ .index) a x)
    (db : Derives R (.exp σ .index) b y) (dc : Derives R (.exp σ .index) c z)
    (left : Expression R a x) (right : Expression R b y) (limit : Expression R c z)
    (ctx : Scope g R s) (lev : depth σ ≤ g.level) :
    Evaluates g R s w st .index (do
      AArch64Cde.bounded mul (← expressionAction x) (← expressionAction y) (← expressionAction z) policy)
      (do boundedResult (value mul (← a st) (← b st)) (← c st) policy) := by
  have last (i j : Slot) := (ctx.expr dc).bind fun l => Forward.bounded mul i j l policy
  refine (left.eval lev).bind (ctx.expr da) (fun i => (ctx.expr db).bind (last i)) ?_
  intro u w1 i r v e k first rv
  refine (right.eval lev).bind (ctx.expr db) (last i) ?_
  intro q w2 j s' v' f h snd sv
  refine (limit.eval lev).bind (ctx.expr dc) (fun _ => Forward.bounded ..) ?_
  intro m w3 l z' n g' k' lim nv
  change r.toNat = v at rv
  change s'.toNat = v' at sv
  change z'.toNat = n at nv
  subst v v' n
  exact Evaluates.bounded mul policy ((first.keep f h).keep g' k') (snd.keep g' k') lim

theorem Expression.sizeAdd (da : Derives R (.exp σ .index) a x)
    (db : Derives R (.exp σ .index) b y) (dc : Derives R (.exp σ .index) c z)
    (left : Expression R a x) (right : Expression R b y) (limit : Expression R c z) :
    Expression R ((Semantics.kernelOperations env).sizeOps.add a b c policy)
      (kernelOperations.sizeOps.add x y z policy) := by
  refine Expression.of_eval (act := do
    AArch64Cde.bounded false (← expressionAction x) (← expressionAction y) (← expressionAction z) policy) rfl ?_
  intro g s w st ctx lev
  cases policy <;> exact Expression.bounded false da db dc left right limit ctx lev

theorem Expression.sizeMul (da : Derives R (.exp σ .index) a x)
    (db : Derives R (.exp σ .index) b y) (dc : Derives R (.exp σ .index) c z)
    (left : Expression R a x) (right : Expression R b y) (limit : Expression R c z) :
    Expression R ((Semantics.kernelOperations env).sizeOps.mul a b c policy)
      (kernelOperations.sizeOps.mul x y z policy) := by
  refine Expression.of_eval (act := do
    AArch64Cde.bounded true (← expressionAction x) (← expressionAction y) (← expressionAction z) policy) rfl ?_
  intro g s w st ctx lev
  cases policy <;> exact Expression.bounded true da db dc left right limit ctx lev


end Preservation
end LeanGen.AArch64
