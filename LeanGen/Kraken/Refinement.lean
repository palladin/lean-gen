import LeanGen.Kraken.Correctness

/-! Relate two Kraken implementations of a read-only UInt64 array reduction.
Both entries are at directive zero. The two calls can have independent code
layouts, input addresses, stack budgets, return addresses and scratch registers. -/

set_option autoImplicit false

namespace LeanGen.AArch64
open Kraken (WellFormedLayout)
open Kraken.AArch64.AAPCS64

/-- All legal calls on the given input return the specified machine word.
The stack and callee-saved registers are restored, and the input and the
rest of caller memory are preserved. -/
def ArrayReturns (p : Program) (bytes : Nat) (xs : Array UInt64) (value : UInt64) : Prop :=
  ∀ [WellFormedLayout p] (base : UInt64) (rest : DataMem) (ra : Int64) (t : MachineData),
    arrayCall xs base rest bytes ra t →
    Eventually (step1 p.toExecutable)
      (fun s => s.pc = ra ∧ s.data.regs.X0 = value ∧
        Ret bytes (inputWords xs base rest) ra t s.data)
      ⟨t, p.toExecutable.addrOf 0⟩

/-- Each reference call must return. At that return point, the optimized
program must return the very same X0 for every valid call on the same input.
Neither execution fixes a fuel budget or observes private stack contents. -/
def ArrayRefinement (reference optimized : Program) (refBytes optBytes : Nat) : Prop :=
  ∀ [WellFormedLayout reference] (xs : Array UInt64) (base : UInt64) (rest : DataMem)
    (ra : Int64) (t : MachineData), xs.size * 8 ≤ 2 ^ 64 →
    arrayCall xs base rest refBytes ra t →
    Eventually (step1 reference.toExecutable)
      (fun s => s.pc = ra ∧ Ret refBytes (inputWords xs base rest) ra t s.data ∧
        ArrayReturns optimized optBytes xs s.data.regs.X0)
      ⟨t, reference.toExecutable.addrOf 0⟩

end LeanGen.AArch64
