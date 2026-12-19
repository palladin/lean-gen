import LeanGenTests.Effects.Kernel
import LeanGenTests.Effects.Spec
import LeanGen.Semantics.Proc

/-! Interpret both operations with the same handlers and initial state as the specification. -/

set_option autoImplicit false

namespace LeanGenTests.Effects

open LeanGen

variable {W : Type}

private abbrev backend (W : Type) := Semantics.backendWith (fun _ => 0) W

/-- Run the action once and pass a constant expression to its continuation. -/
private def interpretRandom (random : Random (StateM W UInt32)) :
    Random (Kernel.Draw (backend W) .empty) where
  nextUInt32 use w :=
    let (x, next) := random.nextUInt32.run w
    use (fun _ => .ok x) next

private def interpretConsole (out : Console UInt32 (StateM W Unit)) :
    Console ((backend W).Exp .empty .u32) ((backend W).Stm .empty .unit) where
  printInt value w := do
    let x ← value w
    return (out.printInt x).run w

private def interpret (ctx : Spec.Ctx (StateM W)) : Kernel.Ctx (backend W) .empty where
  out := interpretConsole ctx.out
  random := interpretRandom ctx.random

/-- Preserve the final handler state alongside the sum. -/
def runKernel (ctx : Spec.Ctx (StateM W)) (w : W) : Except Semantics.Fault (UInt64 × W) :=
  Kernel.drawAndSum (backend W) (interpret ctx) w

/-- The two handlers may inspect and modify the same state, so their order matters. -/
theorem drawAndSum_correct (ctx : Spec.Ctx (StateM W)) (w : W) :
    runKernel ctx w = .ok ((Spec.drawAndSum ctx).run w) := by
  rfl

/-- The concrete generator and output buffer implement the seeded specification
for every input seed and both initial cell values. -/
theorem proc_correct {name : String} {f : Semantics.EntryPoint [.base .u32] .u64 (some .u32)}
    (linked : Semantics.runProc name Kernel.proc = .ok f) (seed a b : UInt32) :
    f seed #[a, b] = .ok (Spec.runSeeded seed) := by
  unfold Semantics.runProc at linked
  obtain ⟨_, _, h⟩ := CdeTop.exists_of_bind_eq_ok linked
  cases h
  rfl

end LeanGenTests.Effects
