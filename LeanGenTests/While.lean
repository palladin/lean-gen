import LeanGenTests.CCall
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

private def kernel (C : Cde) (x : C.Exp Unit .u8) : C.Stm Unit .u32 :=
  C.withLocal x fun i => C.seq (C.while_ (C.gt (C.dref i) (C.lit 0)) (C.addAssign i (C.lit 2)))
    (C.ret (C.u32 7))

example : Semantics.execute (kernel Semantics.backend (Semantics.backend.lit 1)) = .error .diverged := by
  have h := stays_in_loop ((1 : UInt8), ()) (by rfl)
  with_unfolding_all
    change (Prod.fst <$> (do
      let (v, (_, outer)) ← (do
        let (_, s) ← Semantics.whileLoop byteGuard step ((1 : UInt8), ())
        pure ((7 : UInt32), s))
      pure (v, outer))) = _
  rw [h]
  rfl

private def loopProc (C : CdeTop) : C.Proc [.base .u8] .u32 :=
  C.argBase "x" fun x => C.procBody (kernel C x)

private def caller (C : CdeTop) : C.Module (CdeTop.Ref C [.base .u8] .u32) := do
  let loop ← C.define "byte_cycle" (loopProc C)
  C.define "ignore_cycle_result" <| C.argBase "x" fun x =>
    C.procBody (C.letL (loop x) fun _ => C.ret (C.u32 17))

private def countedCaller (C : CdeTop) (useFin : Bool) : C.Module (CdeTop.Ref C [.array .u8] .u32) := do
  let cycle ← C.define "byte_cycle" (loopProc C)
  C.define "cycle_in_loop" <| C.argArray "xs" fun xs =>
    let visit (x : C.Exp Unit .u8) := C.letL (cycle x) fun _ => C.unit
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

/-- The semantic proof supplies the divergent input. Bound the executable observation
with a child process and reap it even when the regression fails. -/
private def checkCycle {α : Type} (compiled : CCall.Compiled α UInt32) (encode : Array α → String)
    (even : Array α) (oddInput : α) (evenResult : UInt32) : IO Nat := do
  unless (← compiled.invokeMany even) == Array.replicate even.size evenResult do
    throw (IO.userError s!"Incorrect terminating byte cycle: {compiled.executable}")
  let request := compiled.executable.withFileName "odd-cycle.txt"
  IO.FS.writeFile request (encode #[oddInput])
  if let some rc ← exitWithin compiled.executable request 400 then
    throw (IO.userError s!"Divergent byte cycle exited with {rc}: {compiled.executable}")
  IO.FS.removeFile request
  return even.size + 1

def check (dir : System.FilePath) (mode : CCall.CompilerMode) : IO Nat := do
  let direct ← CCall.compileProc dir mode "byte_cycle" (loopProc CCde.top)
  let indirect ← CCall.compileModule dir mode (caller CCde.top)
  let scalar c := checkCycle c (CCall.encodeProc [.base .u8]) #[0, 2, 254] 1
  let mut count := (← scalar direct 7) + (← scalar indirect 17)
  for element in [false, true] do
    let store ← CCall.compileModule dir mode (checkedStore CCde.top element)
    unless (← store.invokeMany #[0]) == #[7] do throw (IO.userError "Incorrect value in checked store")
    checkRejected store (CCall.encodeProc [.base .u8]) "store-destination-before-value" 1
    count := count + 2
  for useFin in [false, true] do
    let compiled ← CCall.compileModule dir mode (countedCaller CCde.top useFin)
    count := count + (← checkCycle compiled (CCall.encodeProc [.array .u8]) #[#[], #[2], #[0, 254]] #[1] 17)
  return count

end LeanGenTests.While
