import LeanGen.CdeTop
import LeanGen.Examples.Array
import LeanGenTests.Effects.Operations

/-! Each draw supplies a snapshot to the rest of the kernel. -/

set_option autoImplicit false

namespace LeanGenTests.Effects.Kernel

open LeanGen LeanGen.Examples
open scoped LeanGen.Cde

variable {σ : Cde.Region}

/-- A draw can precede a statement of any result type in the current scope. -/
abbrev Draw (C : Cde) (σ : Cde.Region) :=
  {t : Cde.Ty} → (C.Exp σ .u32 → C.Stm σ t) → C.Stm σ t

/-- Both handlers emit statements in the kernel's current region. -/
structure Ctx (C : Cde) (σ : Cde.Region) where
  out : Console (C.Exp σ .u32) (C.Stm σ .unit)
  random : Random (Draw C σ)

def drawAndSum (C : Cde) (ctx : Ctx C σ) : C.Stm σ .u64 :=
  cde {
    let x ← ctx.random.nextUInt32
    ctx.out.printInt x
    let y ← ctx.random.nextUInt32
    ctx.out.printInt y
    return C.cast .u64 x + C.cast .u64 y
  }

/-- Snapshot the new word before updating the seed. The second draw cannot change
the first word when it is used again in the sum. -/
def seeded (C : Cde) (seed : C.Local σ .u32) : Random (Draw C σ) where
  nextUInt32 use :=
    C.letL (C.dref seed * C.lit 1664525 + C.lit 1013904223) fun x =>
      C.seq (C.assign seed x) (use x)

/-- The caller supplies the initial seed and two writable slots for the printed words. -/
def proc (C : CdeTop) : C.Proc [.base .u32] .u64 (some .u32) :=
  C.argBase "seed" fun seed =>
    C.argArray .write "printed" fun dst =>
      C.withLocal (C.weaken seed) fun state =>
        C.withLocal (C.index 0) fun pos =>
          drawAndSum C {
            out := ⟨emitCell C (C.weakenLocal (C.weakenLocal dst)) pos⟩
            random := seeded C (C.weakenLocal state)
          }

end LeanGenTests.Effects.Kernel
