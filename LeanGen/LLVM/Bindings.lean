import LeanGen.LLVM.Parameters
import LeanGen.LLVM.MemoryPreservation
import LeanGen.LLVM.Fragments
import LeanGen.LLVM.StraightLine

/-! Typed substitutions for the source values bound to native SSA variables. -/

set_option autoImplicit false
namespace LeanGen.LLVM.Preservation
open Cde (Region Ty Dim)
open Lean.IR (VarId)

/-- The only array values a binder can capture directly come from immutable caller buffers.
Pointers to mutable locals retain their typed location path through the slot map. -/
def Captured (env : Dim.Env) (w : SizeWidth) (caller : Eval.Memory) (slots : Nat → Nat) :
    (t : Ty) → t.denoteIn env → Eval.Value → Prop
  | .array n t, x, raw => ∃ a : CellAddress, raw = a.pointer w (.array n t) ∧ ObjectRep env w slots caller a (.array n t) x
  | t, x, raw => LeafRep env w slots t x raw

/-- A scoped variable carries a constant source operand, a previously issued SSA ID, and
its represented value. A fresh lexical slot can be reused freely above the current scope. -/
def BoundOperand {env : Dim.Env} (w : SizeWidth) (caller : Eval.Memory) (level : Nat) (slots : Nat → Nat)
    (vars : Nat) (regs : Eval.Registers) (σ : Region) (t : Ty) (a : (Semantics.kernelOperations env).Exp σ t)
    (b : LLVMCde.kernelOperations.Exp σ t) : Prop :=
  ∃ (value : t.denoteIn env) (id : VarId) (raw : Eval.Value), (∀ s, a s = .ok value) ∧
    LLVMCde.expressionAction b = pure id ∧ id.idx < vars ∧ Eval.lookup regs (.var id) = .ok raw ∧
    ∀ placement, (∀ i, i < level → placement i = slots i) → Captured env w caller placement t value raw

def Bindings {env : Dim.Env} (R : CdeTop.Operations.Relation (Semantics.kernelOperations env) LLVMCde.kernelOperations)
    (w : SizeWidth) (caller : Eval.Memory) (level : Nat) (slots : Nat → Nat) (vars : Nat) (regs : Eval.Registers) : Prop :=
  ∀ σ t a b, R.exp σ t a b → BoundOperand w caller level slots vars regs σ t a b

variable {env : Dim.Env} {w : SizeWidth} {caller : Eval.Memory} {level vars : Nat} {slots : Nat → Nat}
variable {R : CdeTop.Operations.Relation (Semantics.kernelOperations env) LLVMCde.kernelOperations}

/-- Earlier logical operands survive subsequent SSA instructions in the same frame. -/
theorem Bindings.frame {before after : Eval.Frame} {joins more : Nat} (old : Bindings R w caller level slots vars before.regs)
    (scope : FrameScope vars joins before after) (room : vars ≤ more) : Bindings R w caller level slots more after.regs := by
  intro σ t a b h
  obtain ⟨value, id, raw, src, code, idFit, read, represented⟩ := old σ t a b h
  refine ⟨value, id, raw, src, code, Nat.lt_of_lt_of_le idFit room, ?_, represented⟩
  simpa only [Eval.lookup, scope.register id.idx idFit] using read

/-- Opening a local changes the allocation at its own lexical level only. In particular,
captured pointers to outer locals still denote the same cells. -/
theorem Bindings.enter {r : Region} {regs : Eval.Registers} (id : Nat)
    (old : Bindings R w caller (depth r) slots vars regs) :
    Bindings R w caller (depth r+1) (enterSlot slots r id) vars regs := by
  intro σ t a b h
  obtain ⟨value, v, raw, src, code, bound, read, rep⟩ := old σ t a b h
  refine ⟨value, v, raw, src, code, bound, read, fun placement same => rep placement ?_⟩
  intro i hi
  rw [same i (by omega)]
  simp [enterSlot, Nat.ne_of_lt hi]

/-- Instantiate the scoped induction hypothesis with the current source value, including
loop indices whose values change every time the same target register is entered. -/
theorem Bindings.bind {regs : Eval.Registers} {σ : Region} {t : Ty} {x : t.denoteIn env} {id : VarId} {raw : Eval.Value}
    (old : Bindings R w caller level slots vars regs) (bound : id.idx < vars) (read : Eval.lookup regs (.var id) = .ok raw)
    (represented : ∀ placement, (∀ i, i < level → placement i = slots i) → Captured env w caller placement t x raw) :
    Bindings (R.bind (σ := σ) (t := t) (fun _ => .ok x) (LLVMCde.register id)) w caller level slots vars regs := by
  intro scope type a b h
  cases h with
  | here => exact ⟨x, id, raw, fun _ => rfl, rfl, bound, read, represented⟩
  | outer h => exact old _ _ _ _ h

private theorem captureArray (input : Invocation) (valid : input.Fits w) (k : Cde.Scalar) (xs : Array k.denote)
    (slot : Nat) (len : xs.size = env slot) (stored : input.memory[slot]? = some (.input (.scalar k) (xs.map (fun x => .word (k.toBits x)))))
    (placement : Nat → Nat) : Captured env w input.memory placement (.array (.param slot) (.scalar k))
      (xs.toVector.cast len) (.ptr slot 0) := by
  let block := Eval.Allocation.input (.scalar k) (xs.map (fun x => .word (k.toBits x)))
  let addr : CellAddress := ⟨slot, 0⟩
  have found := Array.getElem?_eq_some_iff.mp stored
  have fits : block.element.allocationFits w block.cells.size = true := by
    have check := Array.all_eq_true.mp valid slot found.1
    rwa [found.2] at check
  refine ⟨addr, by simp [addr, CellAddress.pointer], ⟨block, stored, rfl, ?_, fits⟩, block, stored, ?_⟩
  · simp [cellCount, addr, block, Eval.Allocation.input, len]
  · intro i
    let j : Fin xs.size := i.cast len.symm
    refine ⟨.word (k.toBits xs[j.val]), ?_, ?_⟩
    · simp [block, Eval.Allocation.input, addr, cellCount, j]
      exact ⟨xs[j.val], Array.getElem?_eq_getElem j.isLt, rfl⟩
    · exact Eval.Value.decodeScalar_toBits ..

/-- At the ABI boundary, substituting the marshaled arguments into the actual registers
establishes every source binding in the open statement returned by `kernel_open_body`. -/
theorem Bindings.ofArguments {input : Invocation} {regs : Eval.Registers}
    (valid : input.Fits w) (actual : RegistersMatch input.args regs) (allowed : R.Assumptions (arguments env input)) :
    Bindings R w input.memory level slots input.args.size regs := by
  intro σ t a b var
  cases allowed.exp var with
  | scalar k x i h =>
    exact ⟨x, ⟨i⟩, .word (k.toBits x), fun _ => rfl, rfl, (Array.getElem?_eq_some_iff.mp h).1,
      actual.lookup (x := ⟨i⟩) h, fun _ _ => Eval.Value.decodeScalar_toBits ..⟩
  | array k xs slot i len _ ptr mem =>
    exact ⟨_, ⟨i+1⟩, .ptr slot 0, fun _ => rfl, rfl, (Array.getElem?_eq_some_iff.mp ptr).1,
      actual.lookup (x := ⟨i+1⟩) ptr, fun place _ => captureArray input valid k xs slot len mem place⟩
end LeanGen.LLVM.Preservation
