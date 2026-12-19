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
          send .print (C.cast .u64 x) (C.lit 0) (C.lit 0) fun _ =>
            C.assign count (C.add (C.dref count) (C.lit 1)))
        (C.ret (C.dref count))
  construction := by effect_derivation

#guard (compile "print_above" sig printAbove).isOk
#guard
  let r := eval (handler Spec.seededCtx) printAbove (5, #[7,3,5,9]) {seed := 0} 0
  r.out.toOption == some (2, {seed := 0, printed := #[7,9]}) && r.events.map (·.args.x) == [7,9]
#guard
  let r := eval (handler Spec.seededCtx) printAbove (5, #[]) {seed := 0} 0
  r.out.toOption == some (0, {seed := 0}) && r.events.isEmpty

-- A failed argument must suppress that request without losing earlier ones.
private def failAfterPrint : VerifiedCCde.Effects.Kernel Op [] .u64 where
  build C send :=
    send .print (C.lit 9) (C.lit 0) (C.lit 0) fun _ =>
      send .print (C.check (C.indexLt (C.index 1) (C.index 0)) (C.lit 2))
        (C.lit 0) (C.lit 0) fun x => C.ret x
  construction := by effect_derivation

#guard (compile "fail_after_print" sig failAfterPrint).isOk
#guard
  let r := eval (handler Spec.seededCtx) failAfterPrint () {seed := 0} 0
  match r.out with
  | .error .outOfBounds => r.events.map (·.args.x) == [9]
  | _ => false

-- An unrelated signature uses all three argument slots. Each iteration
-- reads the reply stored by the preceding one.
private def update : VerifiedCCde.Effects.Kernel Unit [.base .u64] .u64 where
  build C send x :=
    C.newArray (.array fun _ : Fin 1 => .value x) fun p =>
      C.seq (C.for_ (C.index 0) (C.index 2) fun i =>
        send () (C.arrayGet' (C.load p) (C.fin 0)) (C.sizeOps.toUInt64 i) (C.lit 10) fun reply =>
          C.arraySet (.here p) (C.fin 0) reply)
        (C.ret (C.arrayGet' (C.load p) (C.fin 0)))
  construction := by effect_derivation

private def updateSig : Signature Unit where
  name _ := "lean_gen_update"
  distinct := fun _ _ _ => rfl
  fresh := by intros; rfl

#guard (compile "update_twice" updateSig update).isOk
#guard
  let sum : Handler Unit Unit := fun _ args _ => (args.x + args.y + args.z, ())
  let r := eval sum update 5 () 0
  r.out.toOption == some (26, ()) &&
    r.events.map (·.args) == [⟨5,0,10⟩,⟨15,1,10⟩]

end LeanGenTests.Effects.Control
