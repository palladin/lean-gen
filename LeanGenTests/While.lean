import LeanGen.LLVM.Eval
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

private def kernel (C : Cde) (x : C.Exp .closed .u8) : C.Stm .closed .u32 :=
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
    let visit (x : C.Exp .closed .u8) := C.letL (cycle x) fun _ => C.unit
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

-- The step budget spans named calls. A source bounds failure reaches abort before the cycle.
#guard (do
  let p ← (LLVMCde.compileModule (ordered LLVMCde.top false)).toOption
  return (LLVM.Eval.execute p `order_probe #[.word 1] 128).map Prod.fst) matches some (.error .aborted)

#guard (do
  let p ← (LLVMCde.compileModule (caller LLVMCde.top)).toOption
  return (LLVM.Eval.execute p `ignore_cycle_result #[.word 1] 128).map Prod.fst) matches some (.error .outOfFuel)

/-- Compile the IR for a second ABI and check the order of the two calls in its entry block. -/
private def checkWindowsOrder : IO Unit := do
  let clang ← NativeCall.clang
  for comparison in [false, true] do
    let p ← IO.ofExcept (LLVMCde.compileModule (ordered LLVMCde.top comparison))
    let src ← IO.ofExcept (p.toLLVM ⟨.w64, "x86_64-pc-windows-msvc"⟩)
    let out ← IO.Process.output {cmd := clang, args := #["-target", "x86_64-pc-windows-msvc",
      "-O0", "-S", "-emit-llvm", "-x", "ir", "-", "-o", "-"]} (some src)
    unless out.exitCode == 0 do throw (IO.userError out.stderr)
    let entry := ((out.stdout.splitOn "@order_probe(").getLast! |>.splitOn "\n}").head!
    let [before, after] := entry.splitOn "@first_arg(" | throw (IO.userError "Missing first operand")
    unless !before.contains "@second_arg(" && after.contains "@second_arg(" do
      throw (IO.userError s!"Incorrect operand order in Windows x64 output:\n{entry}")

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

def check (dir : System.FilePath) (mode : NativeCall.CompilerMode) : IO Nat := do
  let direct ← NativeCall.compileProc dir mode "byte_cycle" (loopProc LLVMCde.top)
  let indirect ← NativeCall.compileModule dir mode (caller LLVMCde.top)
  let scalar c := checkCycle c #[0, 2, 254] 1
  let mut count := (← scalar direct 7) + (← scalar indirect 17)
  for comparison in [false, true] do
    let target ← NativeCall.compileModule dir mode (ordered LLVMCde.top comparison)
    unless (← target.invokeMany #[0]) == #[10] do throw (IO.userError "Incorrect ordered call result")
    checkRejected target "left-fault-before-right-loop" 1
    count := count + 2
  if mode.name == "O2" then checkWindowsOrder
  let guarded ← NativeCall.compileModule dir mode (guardedCalls LLVMCde.top)
  let inputs := #[0, 1, 2, 3, 10, 0xffffffff]
  unless (← guarded.invokeMany inputs) == inputs.map (min · 3) do
    throw (IO.userError "Incorrect condition evaluation in guarded_calls")
  count := count + inputs.size
  for element in [false, true] do
    let store ← NativeCall.compileModule dir mode (checkedStore LLVMCde.top element)
    unless (← store.invokeMany #[0]) == #[7] do throw (IO.userError "Incorrect value in checked store")
    checkRejected store "store-destination-before-value" 1
    count := count + 2
  for useFin in [false, true] do
    let compiled ← NativeCall.compileModule dir mode (countedCaller LLVMCde.top useFin)
    count := count + (← checkCycle compiled #[#[], #[2], #[0, 254]] #[1] 17)
  return count

end LeanGenTests.While
