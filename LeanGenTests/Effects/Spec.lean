import LeanGenTests.Effects.Operations

/-! Specifications for kernels using random input and console output. -/

set_option autoImplicit false

namespace LeanGenTests.Effects.Spec

/-- The two effects required by this example, interpreted in the same monad. -/
structure Ctx (m : Type → Type) where
  out : Console UInt32 (m Unit)
  random : Random (m UInt32)

def drawAndSum {m : Type → Type} [Monad m] (ctx : Ctx m) : m UInt64 := do
  let x ← ctx.random.nextUInt32
  ctx.out.printInt x
  let y ← ctx.random.nextUInt32
  ctx.out.printInt y
  return x.toUInt64 + y.toUInt64

/-- The guard sees the entire first word. The console and subsequent
draws use UInt32. An exhausted input source supplies zero. -/
def printUntilZero (first : UInt64) (draws : List UInt32) : UInt64 × List UInt32 :=
  (0, if first == 0 then [] else first.toUInt32 :: draws.takeWhile (· != 0))

def liveCtx : Ctx IO where
  out := ⟨IO.println⟩
  random := ⟨do return (← IO.rand 0 (UInt32.size - 1)).toUInt32⟩

/-- Run with Lean's random source and standard output. -/
def live : IO UInt64 := drawAndSum liveCtx

structure World where
  seed : UInt32
  printed : Array UInt32 := #[]
  deriving BEq, Repr

/-- A reproducible linear congruential generator with arithmetic modulo 2^32. -/
def seeded : Random (StateM World UInt32) where
  nextUInt32 := do
    let next := (← get).seed * 1664525 + 1013904223
    modify fun w => { w with seed := next }
    return next

def capture : Console UInt32 (StateM World Unit) where
  printInt x := modify fun w => { w with printed := w.printed.push x }

def seededCtx : Ctx (StateM World) where
  out := capture
  random := seeded

/-- Observe the return value and the ordered print events of a seeded run. -/
def runSeeded (seed : UInt32) : UInt64 × Array UInt32 :=
  let (sum, world) := (drawAndSum seededCtx).run { seed }
  (sum, world.printed)

end LeanGenTests.Effects.Spec
