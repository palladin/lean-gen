import LeanGen.Kraken.ExecutePreservation
import LeanGen.Kraken.KernelPreservation
import LeanGenTests.NativeCall
import Std.Tactic.BVDecide

set_option autoImplicit false

namespace LeanGenTests.While

open LeanGen LeanGen.Testing Lean.Order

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
  · intro run ih s hs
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
-- forever. Both observations are about the same compiled instructions.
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

private theorem checkedCycle_agrees : ∃ fs, AArch64Cde.compileKernel "checked_cycle" checkedCycle = .ok fs ∧
    AArch64.Preservation.Agrees (ps := [.base .u8]) (k := .u32) "checked_cycle" fs
      (fun x => .error (if x = 0 then .diverged else .outOfBounds)) := by
  have success : (AArch64Cde.compileKernel "checked_cycle" checkedCycle).isOk := by rfl'
  cases h : AArch64Cde.compileKernel "checked_cycle" checkedCycle with
  | error msg => rw [h] at success; contradiction
  | ok fs =>
    rw [← checkedCycle_source]
    exact ⟨fs, rfl, AArch64.compileKernel_correct checkedCycle h⟩

-- The same source proof also controls the concrete runner for every fuel
-- budget. A finite failed check is distinguishable from an infinite loop.
open AArch64 in
example : ∃ fs, AArch64Cde.compileKernel "checked_cycle" checkedCycle = .ok fs ∧
    ∃ bytes, ∀ (x : UInt8) (d : MachineData) (rest : DataMem),
      let args := Preservation.actuals [.base .u8] x
      Preservation.Passed d.regs 0 args →
      Runner.Ready bytes (Preservation.caller d.regs rest 0 args) d →
      if x = 0 then ∀ fuel, fs.execute "checked_cycle" d fuel = .error "out of fuel"
      else Finishes (fs.execute "checked_cycle" d) (.error "aborted") := by
  obtain ⟨fs, compiled, _⟩ := checkedCycle_agrees
  obtain ⟨bytes, _, _, proof⟩ := compileKernel_execute_correct checkedCycle compiled
  refine ⟨fs, compiled, bytes, ?_⟩
  intro x d rest args passed stack
  have obs := proof x d rest passed stack
  simp only [checkedCycle_source] at obs
  by_cases hx : x = 0
  · rw [ite_eq_left hx]
    rw [ite_eq_left hx] at obs
    exact obs
  · rw [ite_eq_right hx]
    rw [ite_eq_right hx] at obs
    exact obs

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

-- One fuel budget covers all calls. Both comparisons and arithmetic evaluate left to right.
#guard [false, true].all fun comparison => (do
  let p ← AArch64Cde.compileModule (ordered AArch64Cde.top comparison)
  p.execute "order_probe" (AArch64.machine { X0 := 1 }) 128) matches .error "aborted"

#guard (do
  let p ← AArch64Cde.compileModule (caller AArch64Cde.top)
  p.execute "ignore_cycle_result" (AArch64.machine { X0 := 1 }) 128) matches .error "out of fuel"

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

/-- The semantic proof supplies the divergent input. Bound the executable observation
with a child process and reap it even when the regression fails. -/
private def checkCycle {α : Type} (compiled : NativeCall.Compiled α UInt32)
    (even : Array α) (oddInput : α) (evenResult : UInt32) : IO Nat := do
  unless (← compiled.invokeMany even) == Array.replicate even.size evenResult do
    throw (IO.userError s!"Incorrect terminating byte cycle: {compiled.executable}")
  let request := compiled.executable.withFileName "odd-cycle.txt"
  IO.FS.writeFile request (compiled.encodeRequest #[oddInput])
  if let some rc ← exitWithin compiled.executable request 400 then
    throw (IO.userError s!"Divergent byte cycle exited with {rc}: {compiled.executable}")
  IO.FS.removeFile request
  return even.size + 1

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

private def checkControl (dir : System.FilePath) (runner : NativeCall.Runner) : IO Nat := do
  let loop ← NativeCall.compileProc dir runner "stepped" (stepped runner.compiler.top)
  let inputs := #[(1, 12, 3), (-4, 3, 2), (7, 7, 1), (Int32.maxValue - 1, Int32.maxValue, 3)]
  unless (← loop.invokeMany inputs) == #[12, -4, 0, Int32.maxValue - 1] do
    throw <| IO.userError "Incorrect guarded, signed loop"
  checkRejected loop "zero-step" (0, 3, 0)
  checkRejected loop "negative-step" (0, 3, -1)
  let again ← NativeCall.compileProc dir runner "retry" (retry runner.compiler.top)
  unless (← again.invokeMany #[0, 1, 2, 3, 4]) == #[0, 1, 2, 99, 99] do
    throw <| IO.userError "Incorrect continuation or retry"
  return inputs.size + 2 + 5

def check (dir : System.FilePath) (runner : NativeCall.Runner) : IO Nat := do
  -- A timeout and a bounds failure are distinct observations of the same code.
  let cycle ← IO.ofExcept (X64Cde.compileKernel "checked_cycle" checkedCycle)
  for (x, expected) in [(0, X64.Outcome.outOfFuel), (1, .aborted)] do
    let result ← X64.execute cycle { entry := "checked_cycle", args := #[x], fuel := 256 }
    unless result == expected do
      throw <| IO.userError s!"Kraken x86-64 checked_cycle({x}) returned {repr result}"
  let direct ← NativeCall.compileProc dir runner "byte_cycle" (loopProc runner.compiler.top)
  let indirect ← NativeCall.compileModule dir runner (caller runner.compiler.top)
  let scalar c := checkCycle c #[0, 2, 254] 1
  let mut count := (← scalar direct 7) + (← scalar indirect 17) + (← checkControl dir runner)
  for comparison in [false, true] do
    let target ← NativeCall.compileModule dir runner (ordered runner.compiler.top comparison)
    unless (← target.invokeMany #[0]) == #[10] do throw (IO.userError "Incorrect ordered call result")
    checkRejected target "left-fault-before-right-loop" 1
    count := count + 2
  let guarded ← NativeCall.compileModule dir runner (guardedCalls runner.compiler.top)
  let inputs := #[0, 1, 2, 3, 10, 0xffffffff]
  unless (← guarded.invokeMany inputs) == inputs.map (min · 3) do
    throw (IO.userError "Incorrect condition evaluation in guarded_calls")
  count := count + inputs.size
  for element in [false, true] do
    let store ← NativeCall.compileModule dir runner (checkedStore runner.compiler.top element)
    unless (← store.invokeMany #[0]) == #[7] do throw (IO.userError "Incorrect value in checked store")
    checkRejected store "store-destination-before-value" 1
    count := count + 2
  for useFin in [false, true] do
    let compiled ← NativeCall.compileModule dir runner (countedCaller runner.compiler.top useFin)
    count := count + (← checkCycle compiled #[#[], #[2], #[0, 254]] #[1] 17)
  return count

end LeanGenTests.While
