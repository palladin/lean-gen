import LeanGen.VerifiedCCde.Preservation.Pair
import LeanGen.VerifiedCCde.Preservation.CastStep

/-! Compose two integer computations without fixing their order of evaluation. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

variable {X : Ctx} {m : Mem} {a b : Expr} {n : ExprNode} {ty : QualType}
    {x y z : Int} {r t : RExpr}

/-- A binary node waits for both operands and combines their read footprints. -/
structure IntNode (X : Ctx) (m : Mem) (n : ExprNode) (ty : QualType) (a b : Expr)
    (x y z : Int) : Prop where
  src : Inert X.L X.act m (.src (value ty n))
  kids : kidsOf n = some [a, b]
  unfoldOnly : ∀ t m', Red X (.src (value ty n)) m t m' →
    t = .op n ty [.src a, .src b] ∧ m' = m
  safe : ∀ r t, (∀ mem, r.done.isSome → t.done.isSome → ∃ q m', Red X (.op n ty [r,t]) mem q m') →
    Inert X.L X.act m (.op n ty [r,t])
  wait : ∀ r t q m', Quiet X m r → Quiet X m t → Red X (.op n ty [r,t]) m q m' →
    r.done.isSome ∧ t.done.isSome
  compute : ∀ f g, NoConflict [f,g] → ∀ mem, Red X (.op n ty [.val (.int x) f, .val (.int y) g]) mem
    (.val (.int z) (f ++ g)) mem
  unique : ∀ f g q m', Red X (.op n ty [.val (.int x) f, .val (.int y) g]) m q m' →
    q = .val (.int z) (f ++ g) ∧ m' = m

theorem IntNode.eval (rule : IntNode X m n ty a b x y z)
    (left : Settles X m (isValue (.int x)) (.src a))
    (right : Settles X m (isValue (.int y)) (.src b)) :
    Settles X m (isValue (.int z)) (.src (value ty n)) := by
  refine .source rule.src (Red.unfold rule.kids) rule.unfoldOnly ?_
  refine Settles.pair left right ?_ rule.wait ?_
  · intro r t active
    apply rule.safe
    intro mem dr dt
    rcases active with h | h <;> simp [h] at *
  · rintro _ _ qa qb da db ⟨f, rfl⟩ ⟨g, rfl⟩
    have fa : Reads f := by simpa [RExpr.touched] using qa.reads
    have fb : Reads g := by simpa [RExpr.touched] using qb.reads
    have step := rule.compute f g (noConflict_reads (by simp [fa, fb]))
    refine Settles.applyPair qa qb da db (rule.safe _ _ (fun mem _ _ => ⟨_, _, step mem⟩))
      (step m) ?_
    intro r m' red
    obtain ⟨rfl, rfl⟩ := rule.unique _ _ _ _ red
    exact ⟨rfl, .val (reads_append fa fb)⟩

private theorem arith_inert {op : ArithOp} {k : ArithKind}
    (step : ∀ mem, r.done.isSome → t.done.isSome →
      ∃ q m', Red X (.op (.arith op k a b false) ty [r,t]) mem q m') :
    Inert X.L X.act m (.op (.arith op k a b false) ty [r,t]) := by
  scalar_inert
  · intro ub
    cases ub with
    | nullptrAccess hn => simp [NullptrRedex] at hn
    | earlyRead h | earlyVolObj h => simp [compoundLhs] at h
    | bitField _ hb _ => cases hb
    | volObj ha | volAgg ha => simp [accessed] at ha
    | volBitField ha => simp [bfAccessed] at ha
    | volVa ha => simp [vaAccessed] at ha
    | picked _ hr => simp [RedReadsChar, readTarget] at hr
    | placed _ slice stuck => exact stuck (step _ (slice.1 _ (by simp)) (slice.1 _ (by simp)))
  · exact fun ready => step _ (ready.1 r (by simp)) (ready.1 t (by simp))

theorem Settles.arithmetic {op : ArithOp} {k : ArithKind} {s : Bool} {width : Nat}
    (kind : arithIntOf k = some (s, width))
    (left : Settles X m (isValue (.int x)) (.src a))
    (right : Settles X m (isValue (.int y)) (.src b))
    (result : intArith op s width x y = some z) :
    Settles X m (isValue (.int z)) (.src (value ty (.arith op k a b false))) := by
  refine IntNode.eval ?_ left right
  refine ⟨?_, rfl, ?_, fun _ _ => arith_inert, ?_, fun _ _ h _ => .arith kind h result, ?_⟩
  · unfold value
    scalar_inert
    · scalar_ub id
    · simp [RedInSlice]
  · intro t m' red
    unfold value at red
    cases red with
    | vmUnfold kids => simp [vmKids] at kids
    | unfold kids => simp [kidsOf] at kids; subst_vars; exact ⟨rfl, rfl⟩
  · intro r t q m' l h red
    cases red <;> try exact ⟨rfl, rfl⟩
    case pendLift _ inside => exact (l.notPending h inside).elim
    all_goals simp_all [storeLhs, compoundLhs]
  · intro f g q m' red
    cases red with
    | arith k' _ res =>
      rw [kind] at k'; cases k'
      rw [result] at res; cases res
      exact ⟨rfl, rfl⟩
    | farith flt => cases k <;> simp_all [arithIntOf, arithFltOf]
    | carith cplx => cases k <;> simp_all [arithIntOf, cplxArithOf]
    | vmStride => simp_all [vmStride]
    | pendLift _ inside =>
      have := List.mem_of_getElem? inside
      simp at this

private theorem cmp_inert {op : CmpOp} {k : CmpKind}
    (step : ∀ mem, r.done.isSome → t.done.isSome →
      ∃ q m', Red X (.op (.cmp op k a b false) flag [r,t]) mem q m') :
    Inert X.L X.act m (.op (.cmp op k a b false) flag [r,t]) := by
  scalar_inert
  · intro ub
    cases ub with
    | nullptrAccess hn => simp [NullptrRedex] at hn
    | earlyRead h | earlyVolObj h => simp [compoundLhs] at h
    | bitField _ hb _ => cases hb
    | volObj ha | volAgg ha => simp [accessed] at ha
    | volBitField ha => simp [bfAccessed] at ha
    | volVa ha => simp [vaAccessed] at ha
    | picked _ hr => simp [RedReadsChar, readTarget] at hr
    | placed _ slice stuck => exact stuck (step _ (slice.1 _ (by simp)) (slice.1 _ (by simp)))
  · exact fun ready => step _ (ready.1 r (by simp)) (ready.1 t (by simp))

theorem Settles.comparison {k : CmpKind} {i : LeanCFrontend.IntKind}
    (op : CmpOp) (kind : cmpIsInt k) (ta : a.ty.ty = .int i)
    (left : Settles X m (isValue (.int x)) (.src a))
    (right : Settles X m (isValue (.int y)) (.src b)) :
    Settles X m (isValue (.int (flagValue (cmpNum op x y))))
      (.src (value flag (.cmp op k a b false))) := by
  refine IntNode.eval ?_ left right
  refine ⟨?_, rfl, ?_, fun _ _ => cmp_inert, ?_, fun _ _ h _ => .cmpInt kind h, ?_⟩
  · unfold value
    scalar_inert
    · scalar_ub id
    · simp [RedInSlice]
  · intro t m' red
    unfold value at red
    cases red with
    | vmUnfold kids => simp [vmKids] at kids
    | unfold kids => simp [kidsOf] at kids; subst_vars; exact ⟨rfl, rfl⟩
  · intro r t q m' l h red
    cases red <;> try exact ⟨rfl, rfl⟩
    case pendLift _ inside => exact (l.notPending h inside).elim
    all_goals simp_all [storeLhs, compoundLhs]
  · intro f g q m' red
    cases red
    case cmpInt => exact ⟨rfl, rfl⟩
    case cmpFlt => cases k <;> simp_all [cmpIsInt, cmpFltOf]
    case cmpCplx => cases k <;> simp_all [cmpIsInt, cmpCplxOf]
    case pendLift _ inside => have := List.mem_of_getElem? inside; simp at this
    all_goals simp_all [vmStride, cmpIsInt]

end LeanGen.VerifiedCCde.Preservation
