import LeanGenTests.Effects.Control
import LeanGenTests.Effects.Mixed
import LeanGenTests.Effects.While

/-! Observe the sum and both print events from compiled code. -/

set_option autoImplicit false

namespace LeanGenTests.Effects

open LeanGen

-- Each arrow passes the remaining statements to the draw as a continuation.
example (C : Cde) {σ : Cde.Region} (ctx : Kernel.Ctx C σ) :
    Kernel.drawAndSum C ctx =
      ctx.random.nextUInt32 fun x => C.seq (ctx.out.printInt x) <|
        ctx.random.nextUInt32 fun y => C.seq (ctx.out.printInt y) <|
          C.ret (C.add (C.cast .u64 x) (C.cast .u64 y)) := rfl

-- Each print changes the state read by the next draw. Moving both draws before
-- the first print would produce a different sum.
#guard
  let ctx : Spec.Ctx (StateM UInt32) := {
    out := ⟨fun x => set (x + 1)⟩
    random := ⟨get⟩
  }
  (runKernel ctx 3).toOption == some (7, 5)

#guard Spec.runSeeded 42 == (1462308461, #[1083814273, 378494188])

-- A larger application can reuse the same program and override just the console.
private structure AppCtx (m : Type → Type) extends Spec.Ctx m where
  now : m UInt64

#guard
  let app : AppCtx (StateM Spec.World) := { Spec.seededCtx with now := pure 0 }
  let quiet := { app with out := ⟨fun _ => pure ()⟩ }
  (runKernel quiet.toCtx { seed := 42 }).toOption == some (1462308461, { seed := 378494188 })

#guard (VerifiedCCde.compileWritable "draw_and_sum" Kernel.proc).isOk

-- The native batch checks these seeds alongside generated ones. The sum for 7 exceeds 2^32.
def boundarySeeds : Array UInt32 := #[0, 1, 7, 42, 0x80000000, 0xffffffff]

end LeanGenTests.Effects
