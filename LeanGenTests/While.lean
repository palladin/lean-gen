import LeanGen.VerifiedCCde.KernelCorrectness
import Std.Tactic.BVDecide

set_option autoImplicit false

namespace LeanGenTests.While

open LeanGen Lean.Order
open LeanGen.VerifiedCCde (compileKernel compileModule top)

private abbrev State := UInt8 × Unit
private def byteGuard : Semantics.Exp State .bool := fun s => .ok (decide (0 < s.1))
private def step : Semantics.Stm State .unit := fun s => .ok ((), (s.1 + 2, s.2))
private def odd (x : UInt8) : Prop := x &&& 1 = 1
private theorem positive_of_odd (x : UInt8) : odd x → 0 < x := by unfold odd; bv_decide
private theorem add_two_odd (x : UInt8) : odd x → odd (x + 2) := by unfold odd; bv_decide

local instance {α : Type} : CCPO (Except Semantics.Fault α) :=
  inferInstanceAs (CCPO (FlatOrder (.error .diverged : Except Semantics.Fault α)))

private theorem stays_in_loop : ∀ s : State, odd s.1 → Semantics.whileLoop byteGuard step s = .error .diverged := by
  apply Semantics.whileLoop.fixpoint_induct byteGuard step (fun run => ∀ s, odd s.1 → run s = .error .diverged)
  · apply admissible_pi_apply (fun (s : State) (r : Except Semantics.Fault (Unit × State)) =>
      odd s.1 → r = .error .diverged)
    intro s
    exact admissible_flatOrder _ (fun _ => rfl)
  · intro run _ ih s hs
    simp only [byteGuard, step, decide_eq_true (positive_of_odd _ hs)]
    exact ih _ (add_two_odd _ hs)

private def kernel (C : Cde) (x : C.Exp .empty .u8) : C.Stm .empty .u32 :=
  C.withLocal x fun i => C.seq (C.while_ (C.gt (C.dref i) (C.lit 0)) (C.addAssign i (C.lit 2)))
    (C.ret (C.u32 7))

private theorem odd_diverges :
    Semantics.execute (kernel Semantics.backend (Semantics.backend.lit 1)) = .error .diverged := by
  have h := stays_in_loop ((1 : UInt8), ()) (by rfl)
  with_unfolding_all
    change (Prod.fst <$> (do
      let (v, (_, outer)) ← (do
        let (_, s) ← Semantics.whileLoop byteGuard step ((1 : UInt8), ())
        pure ((7 : UInt32), s))
      pure (v, outer))) = _
  rw [h]
  rfl

-- A failed check must reach abort. If it passes, the odd counter can step
-- forever. Both observations are about the same compiled C body.
private def checkedCycle : CdeTop.Kernel [.base .u8] .u32 := .of fun C =>
  C.argBase "x" fun x =>
    C.procBody (kernel C (C.check (C.equal x (C.lit 0)) (C.lit 1)))

private theorem checkedCycle_source : Semantics.evalKernel checkedCycle =
    fun x => .error (if x = 0 then .diverged else .outOfBounds) := by
  funext x
  change UInt8 at x
  by_cases hx : x = 0
  · subst x
    exact odd_diverges
  · rw [ite_eq_right hx]
    have eq : (x == 0) = false := beq_eq_false_iff_ne.mpr hx
    with_unfolding_all
      change Semantics.execute (kernel Semantics.backend
        (fun _ => if x == 0 then .ok 1 else .error .outOfBounds)) = _
    rw [eq]
    rfl

-- A failed check aborts. Passing the check enters the divergent odd cycle.
set_option maxHeartbeats 3200000 in
example : ∃ (u : VerifiedCCde.Checked) (c : VerifiedCCde.Context),
    compileKernel "checked_cycle" checkedCycle = .ok u ∧
    VerifiedCCde.Preservation.entry "checked_cycle" (VerifiedCCde.scalar .u32) c ∈ u.ast.functions ∧
    ∀ (x : UInt8) (E : VerifiedCC.C.EnvSpec) (f : VerifiedCCde.Preservation.Store),
      f.act.body = VerifiedCCde.Preservation.functionBody c →
      VerifiedCCde.Preservation.Inputs f 0 [.scalar .u8 x] → VerifiedCCde.Ready u ⟨u.source,E⟩ f →
      VerifiedCCde.Preservation.BodyRuns ⟨u.source,E⟩ (VerifiedCCde.Preservation.functionBody c) f
        (.error (if x = 0 then .diverged else .outOfBounds)) .u32 id
        (fun _ g => VerifiedCCde.Preservation.Inputs g 0 [.scalar .u8 x]) := by
  have success : (compileKernel "checked_cycle" checkedCycle).isOk := by decide +kernel
  cases h : compileKernel "checked_cycle" checkedCycle with
  | error msg => rw [h] at success; contradiction
  | ok u =>
    obtain ⟨c,tree,run⟩ := VerifiedCCde.compileKernel_correct h
    refine ⟨u,c,rfl,?_,?_⟩
    · rw [tree]
      exact Array.mem_push.mpr (.inr rfl)
    intro x E f body args pre
    have result := run x E f body args pre
    rw [checkedCycle_source] at result
    exact result

private def loopProc (C : CdeTop) : C.Proc [.base .u8] .u32 :=
  C.argBase "x" fun x => C.procBody (kernel C x)

private def caller (C : CdeTop) : C.Module (CdeTop.Ref C [.base .u8] .u32) := do
  let loop ← C.define "byte_cycle" (loopProc C)
  C.define "ignore_cycle_result" <| C.argBase "x" fun x =>
    C.procBody (C.letL (loop x) fun _ => C.ret (C.u32 17))

private def countedCaller (C : CdeTop) (useFin : Bool) : C.Module (CdeTop.Ref C [.array .u8] .u32) := do
  let cycle ← C.define "byte_cycle" (loopProc C)
  C.define "cycle_in_loop" <| C.argArray .read "xs" fun xs =>
    let visit (x : C.Exp .empty .u8) := C.letL (cycle x) fun _ => C.unit
    let loop := if useFin then C.forFin _ fun i => visit (C.arrayGet' xs i)
      else C.for_ (C.index 0) (C.arrayLen xs) fun i => visit (C.getAtIndex xs i)
    C.procBody (C.seq loop (C.ret (C.u32 17)))

/-- On the odd input the destination faults before the divergent value is evaluated. -/
private def checkedStore (C : CdeTop) (element : Bool) : C.Module (CdeTop.Ref C [.base .u8] .u32) := do
  let cycle ← C.define "byte_cycle" (loopProc C)
  C.define "checked_store" <| C.argBase "x" fun x =>
    C.procBody <| if element then
      C.newArray (.array fun _ : Fin 1 => .value (C.u32 4)) fun p =>
        let x := C.weaken x
        let dest := C.elementAddr p (C.checkFin 1 (C.sizeOps.ofByte x))
        C.seq (C.store dest (cycle x)) (C.ret (C.arrayGet' (C.load p) (C.fin (0 : Fin 1))))
    else
      C.newRef (C.u32 4) fun p =>
        let x := C.weaken x
        let dest := C.check (C.equal x (C.lit 0)) p
        C.seq (C.store dest (cycle x)) (C.ret (C.load p))

example (element : Bool) : ((Semantics.runModule (fun C => checkedStore C element)).map (·.symbol 1)) =
    .ok (.error .outOfBounds) := by cases element <;> rfl'

/-- At one, the first operand faults and the second would run forever. -/
private def ordered (C : CdeTop) (comparison : Bool) : C.Module (CdeTop.Ref C [.base .u8] .u32) := do
  let first ← C.define "first_arg" <| C.argBase (k := .u8) "x" fun x =>
    C.procBody (C.ret (C.check (C.equal x (C.lit 0)) (C.u32 3)))
  let second ← C.define "second_arg" (loopProc C)
  let add ← C.define "combine" <| C.argBase (k := .u32) "a" fun a => C.argBase "b" fun b =>
    C.procBody (C.ret (C.add a b))
  C.define "order_probe" <| C.argBase "x" fun x =>
    let a := first x
    let b := second x
    C.procBody (C.ret (if comparison then C.cond (C.lt a b) (C.u32 10) (C.u32 0) else add a b))

example (comparison : Bool) : ((Semantics.runModule (fun C => ordered C comparison)).map (·.symbol 1)) =
    .ok (.error .outOfBounds) := by cases comparison <;> rfl'

#guard [false, true].all fun flag =>
  (compileModule (ordered top flag)).isOk && (compileModule (checkedStore top flag)).isOk &&
    (compileModule (countedCaller top flag)).isOk
#guard (compileModule (caller top)).isOk

/-- The guard rereads a mutable counter. Skipped operands and branches would fault. -/
private def guardedCalls (C : CdeTop) : C.Module (CdeTop.Ref C [.base .u32] .u32) := do
  let observe ← C.define "observe" <| C.argBase (k := .u32) "x" fun x => C.procBody (C.ret x)
  C.define "guarded_calls" <| C.argBase "n" fun n => C.procBody <|
    C.newRef n fun remaining => C.newRef (C.u32 0) fun visits =>
      let remaining := C.weaken remaining
      let n := C.load remaining
      let count := C.load visits
      let underLimit := C.lt count (C.u32 3)
      let condition := C.and underLimit (C.gt (observe (C.check underLimit n)) (C.u32 0))
      let step := C.seq (C.store remaining (C.sub n (C.u32 1))) (C.store visits (C.add count (C.u32 1)))
      let failed := C.check (C.lt count count) (C.u32 99)
      let done_ := C.or (C.equal count count) (C.equal failed (C.u32 0))
      C.seq (C.while_ condition step) (C.ret (C.cond done_ count failed))

#guard (compileModule (guardedCalls top)).isOk
#guard ((Semantics.runModule guardedCalls).toOption.bind fun f => (f.symbol 5).toOption) == some 3

-- The guard observes the accumulated value. At 1, 4, 7 the sum reaches 12
-- and stops before the next in-range index, 10.
private def stepped : CdeTop.Kernel [.base .i32, .base .i32, .base .i32] .i32 := .of fun C =>
  C.argBase "lo" fun lo => C.argBase "hi" fun hi => C.argBase "step" fun step =>
    C.procBody <| C.withAccumulator (C.int 0) fun sum =>
      C.forInt (C.weaken lo) (C.weaken hi) (fun i => C.addAssign (C.weakenLocal sum) i)
        (guard := some (C.lt (C.dref sum) (C.int 10))) (step := C.weaken step)

private def retry : CdeTop.Kernel [.base .i32] .i32 := .of fun C =>
  C.argBase "limit" fun limit => C.procBody <|
    C.withAccumulator (C.int 0) fun count =>
      let cell := C.weakenLocal (τ := .bool) count
      C.cloop (fun value => C.assign cell value) (some (C.lt (C.dref count) (C.weaken limit)))
        fun finish => C.seqs [
          C.incr cell,
          C.if1 (C.ge (C.dref cell) (C.int 3)) (finish (C.int 99))]

#guard Semantics.evalKernel stepped (1, 12, 3) matches .ok 12
#guard Semantics.evalKernel stepped (0, 3, 0) matches .error .outOfBounds
#guard Semantics.evalKernel retry 2 matches .ok 2
#guard Semantics.evalKernel retry 4 matches .ok 99

#guard (compileKernel "stepped" stepped).isOk
#guard (compileKernel "retry" retry).isOk

end LeanGenTests.While
