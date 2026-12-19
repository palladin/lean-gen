import LeanGen.VerifiedCCde.Preservation.SingleLocal

/-! A stateful loop through both interpreters. -/

set_option autoImplicit false

namespace LeanGenTests.VerifiedC.Mutation
open LeanGen LeanGen.VerifiedCCde LeanGen.VerifiedCCde.Preservation
open VerifiedCC.C

def countdownBody : LocalBody .u64 .u64 := fun C p =>
  C.seq (C.while_ (C.gt (C.dref p) (C.lit 0))
    (C.assign p (C.sub (C.dref p) (C.lit 1)))) (C.ret (C.dref p))

def countdown : CdeTop.Kernel [.base .u64] .u64 := .of (withCopy countdownBody)

theorem countdown_body : countdownBody.Preserves := by
  intro env w lp P b frame
  let Q := extended w P (cellOf .u64) b .u64
  have cell := ScalarExpr.first (env := env) (ρ := .empty) (w := w) (v := cellOf .u64)
    (b := b) (k := .u64) (P := P)
  have zero := ScalarExpr.lit (env := env) (ρ := .local .u64 .empty) (P := Q) (k := .u64) lp 0
  have one := ScalarExpr.lit (env := env) (ρ := .local .u64 .empty) (P := Q) (k := .u64) lp 1
  have test := ScalarExpr.gt lp cell zero
  have diff := ScalarExpr.sub lp cell one
  have store := Fragment.setFirst frame diff
  exact Fragment.seq (Fragment.while_ test (store.weaken fun _ _ h => h.1)) (Fragment.ret cell)

theorem countdown_correct {u : Checked} (compiled : compileKernel "countdown" countdown = .ok u) :
    ∃ c, u.ast = program (c.imports.push (entry "countdown" word c)) c.composites ∧
      ∀ (x : UInt64) (E : EnvSpec) (f : Store), f.act.body = functionBody c → Input f 0 .u64 x →
        f.act.locals "a0" ≠ some f.mem.next → Room f (cellOf .u64) .u64 →
        BodyRuns ⟨u.source, E⟩ (functionBody c) f (Semantics.evalKernel countdown x) .u64 id
          (fun _ d => Input d 0 .u64 x) := by
  obtain ⟨c, built, tree, ok⟩ := countdown_body.compileKernel rfl compiled
  refine ⟨c, tree, ?_⟩
  intro x E f eq input fresh room
  apply ok x E f eq input fresh _ room
  rw [Act.localVar, eq]
  cases built
  rfl


private def test (s : UInt64 × Unit) : Except Semantics.Fault Bool := .ok (decide (0 < s.1))
private def decrement (s : UInt64 × Unit) : Except Semantics.Fault (Unit × UInt64 × Unit) :=
  .ok ((), s.1 - 1, ())

private theorem countdown_loop (x : UInt64) :
    Semantics.whileLoop test decrement (x, ()) = .ok ((), 0, ()) := by
  by_cases pos : 0 < x
  · rw [Semantics.whileLoop_step test decrement (x, ()) (x - 1, ()) (by simp [test, pos]) rfl]
    exact countdown_loop (x - 1)
  · have eq : x = 0 := by
      apply UInt64.toNat_inj.mp
      change ¬ (0 : Nat) < x.toNat at pos
      change x.toNat = 0
      omega
    subst x
    exact Semantics.whileLoop_stop _ _ _ rfl
termination_by x.toNat
decreasing_by
  change (0 : Nat) < x.toNat at pos
  rw [UInt64.toNat_sub_of_le _ _ (show (1 : UInt64) ≤ x from pos)]
  change x.toNat - 1 < x.toNat
  omega

theorem countdown_eval (x : UInt64) : Semantics.evalKernel countdown x = .ok 0 := by
  rw [local_eval (fn := countdownBody) rfl]
  change ((do
    let (_, s) ← Semantics.whileLoop test decrement (x, ())
    pure (s.1, s)) : Except Semantics.Fault _).map Prod.fst = _
  rw [countdown_loop]; rfl

set_option maxHeartbeats 2600000 in
theorem countdown_compiles :
    ∃ (u : Checked) (c : Context), compileKernel "countdown" countdown = .ok u ∧
      u.ast = program (c.imports.push (entry "countdown" word c)) c.composites ∧
      ∀ (x : UInt64) (E : EnvSpec) (f : Store), f.act.body = functionBody c → Input f 0 .u64 x →
        f.act.locals "a0" ≠ some f.mem.next → Room f (cellOf .u64) .u64 →
        BodyRuns ⟨u.source, E⟩ (functionBody c) f (.ok (0 : UInt64)) .u64 id
          (fun _ d => Input d 0 .u64 x) := by
  have success : (compileKernel "countdown" countdown).isOk = true := by decide +kernel
  cases h : compileKernel "countdown" countdown with
  | error _ => rw [h] at success; contradiction
  | ok u =>
    obtain ⟨c, tree, proof⟩ := countdown_correct h
    refine ⟨u, c, rfl, tree, ?_⟩
    intro x E f eq input fresh room
    have result := proof x E f eq input fresh room
    rw [countdown_eval] at result
    exact result

end LeanGenTests.VerifiedC.Mutation
