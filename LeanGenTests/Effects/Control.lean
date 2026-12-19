import LeanGenTests.Effects.External

/-! Control flow, storage and failures around imported calls. -/

set_option autoImplicit false

namespace LeanGenTests.Effects.Control
open LeanGen LeanGen.Effects LeanGen.VerifiedCCde.Effects LeanGenTests.Effects.External

-- Dynamic array length, ordinary local state and a branch that skips some calls.
private def printAbove : VerifiedCCde.Effects.Kernel Op [.base .u32, .array .u32] .u64 where
  build C send floor {n} xs :=
    C.withLocal (C.lit (k := .u64) 0) fun count =>
      C.seq (C.forArray (C.weaken xs) fun x =>
        C.if1 (C.gt x (C.weaken floor)) <|
          C.seq (send.emit .printInt args[x])
            (C.assign count (C.add (C.dref count) (C.lit 1))))
        (C.ret (C.dref count))
  construction := by effect_derivation

#guard (compile "print_above" sig printAbove).isOk
#guard
  let r := eval (handler Spec.seededCtx) printAbove (5, #[7,3,5,9]) {seed := 0} 0
  r.out.toOption == some (2, {seed := 0, printed := #[7,9]}) &&
    r.events.map observation == [.printed 7,.printed 9]
#guard
  let r := eval (handler Spec.seededCtx) printAbove (5, #[]) {seed := 0} 0
  r.out.toOption == some (0, {seed := 0}) && r.events.isEmpty

-- A failed argument must suppress that request without losing earlier ones.
private def failAfterPrint : VerifiedCCde.Effects.Kernel Op [] .u64 where
  build C send :=
    C.seq (send.emit .printInt args[C.lit 9]) <|
      C.seq (send.emit .printInt args[C.check (C.indexLt (C.index 1) (C.index 0)) (C.lit 2)])
        (C.ret (C.lit 0))
  construction := by effect_derivation

#guard (compile "fail_after_print" sig failAfterPrint).isOk
#guard
  let r := eval (handler Spec.seededCtx) failAfterPrint () {seed := 0} 0
  match r.out with
  | .error .outOfBounds => r.events.map observation == [.printed 9]
  | _ => false

end LeanGenTests.Effects.Control
