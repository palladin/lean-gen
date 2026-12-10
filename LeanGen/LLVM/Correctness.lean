import LeanGen.LLVMCde
import LeanGen.LLVM.Eval
import LeanGen.Semantics.Proc
import LeanGen.Cde.ScalarRepresentation

/-! Observations of a standalone Cde procedure at the source and IR calling conventions. -/

set_option autoImplicit false

namespace LeanGen.LLVM

/-- Decode a scalar return at its declared width. Lean floating values preserve both
signed zeros and identify all bit patterns that denote a NaN. -/
def Eval.Value.decodeScalar (k : Cde.Scalar) : Eval.Value → Option k.denote
  | .word n => if n < 2 ^ k.width then some (k.ofBits n) else none
  | _ => none

/-- A raw scalar word denotes exactly one Lean value at its declared width. -/
theorem Eval.Value.decode_word_iff (k : Cde.Scalar) (n : Nat) (x : k.denote) :
    (Eval.Value.word n).decodeScalar k = some x ↔ n < 2 ^ k.width ∧ k.ofBits n = x := by
  by_cases h : n < 2 ^ k.width <;> simp [decodeScalar, h]

theorem Eval.Value.decodeScalar_toBits (k : Cde.Scalar) (v : k.denote) :
    (Eval.Value.word (k.toBits v)).decodeScalar k = some v := by
  simp [decodeScalar, k.toBits_lt v, k.ofBits_toBits]

theorem Eval.Value.decode_int_iff (k : Cde.IntType) (n : Nat) (x : k.denote) :
    (Eval.Value.word n).decodeScalar (.int k) = some x ↔ n = (k.toBitVec x).toNat := by
  constructor
  · intro h
    obtain ⟨width, rfl⟩ := (Eval.Value.decode_word_iff ..).1 h
    change n < 2 ^ k.width at width
    rw [k.toBitVec_ofBits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt width]
  · rintro rfl
    rw [← Cde.IntType.toBits_eq]
    exact Eval.Value.decodeScalar_toBits ..

namespace Preservation

/-- Raw arguments and read-only input allocations for a named procedure. -/
structure Invocation where
  args : Array Eval.Value := #[]
  memory : Eval.Memory := #[]

def Invocation.push (out : Invocation) : (p : CdeTop.Param) → p.Input → Invocation
  | .base k, x => { out with args := out.args.push (.word (k.toBits x)) }
  | .array k, xs =>
    { args := (out.args.push (.word xs.size)).push (.ptr out.memory.size 0)
      memory := out.memory.push (.input (.scalar k) (xs.map (fun x => .word (k.toBits x)))) }

/-- Marshal an array as its length and address. Scalar arguments retain their positions. -/
def Invocation.ofInputs (ps : List CdeTop.Param) (xs : CdeTop.ProcArgs ps) (out : Invocation) : Invocation :=
  CdeTop.ProcArgs.foldl Invocation.push ps xs out

/-- The source dimension slots coincide with the lengths of the actual input allocations. -/
theorem Invocation.input_sizes : (ps : List CdeTop.Param) → (xs : CdeTop.ProcArgs ps) → (out : Invocation) →
    ((ofInputs ps xs out).memory.map (·.cells.size)) = CdeTop.ProcArgs.sizes ps xs (out.memory.map (·.cells.size))
  | [], (), _ => rfl
  | [.base _], _, _ => rfl
  | [.array _], _, _ => by simp [ofInputs, CdeTop.ProcArgs.sizes, CdeTop.ProcArgs.foldl, push, Eval.Allocation.input]
  | .base _ :: q :: ps, (_, xs), out => input_sizes (q :: ps) xs _
  | .array k :: q :: ps, (x, xs), out => by
    have tail := input_sizes (q :: ps) xs (out.push (.array k) x)
    simpa [ofInputs, CdeTop.ProcArgs.sizes, CdeTop.ProcArgs.foldl, push, Eval.Allocation.input] using tail

/-- Every input buffer fits in one target object, including its byte extent. -/
def Invocation.Fits (input : Invocation) (w : SizeWidth) : Prop :=
  input.memory.all (fun a => a.element.allocationFits w a.cells.size) = true

/-- A source return has a finite IR execution with the same decoded result and the caller's
original memory. A failed source bounds check aborts. A divergent source call exhausts every
finite IR budget. The unbounded source runner has no diagnostic iteration limit. -/
def Agrees (r : Cde.Scalar) (source : Except Semantics.Fault r.denote) (ir : Program)
    (name : Lean.Name) (input : Invocation) (w : SizeWidth) : Prop :=
  match source with
  | .ok v => ∃ fuel raw, Eval.execute ir name input.args fuel input.memory w = .ok (raw, input.memory) ∧
      raw.decodeScalar r = some v
  | .error .outOfBounds => ∃ fuel, Eval.execute ir name input.args fuel input.memory w = .error .aborted
  | .error .diverged => ∀ fuel, Eval.execute ir name input.args fuel input.memory w = .error .outOfFuel
  | .error .timeout | .error (.invalidProcedure _) => False

/-- The semantics of the target-specialized emitter input preserves the whole observation. -/
theorem agrees_lower_iff (r : Cde.Scalar) (source : Except Semantics.Fault r.denote)
    (ir : Program) (name : Lean.Name) (input : Invocation) (w : SizeWidth) :
    Agrees r source (ir.lower w) name input w ↔ Agrees r source ir name input w := by
  cases source with
  | ok => simp only [Agrees, Eval.execute_lower]
  | error fault => cases fault <;> simp only [Agrees, Eval.execute_lower]

/-- A standalone kernel agrees with the declarations handed to Lean's LLVM emitter. -/
def KernelCorrect {ps : List CdeTop.Param} {r : Cde.Scalar} (p : CdeTop.Kernel ps r) : Prop :=
  ∀ (name : String) (target : Target) (ir : Program) (xs : CdeTop.ProcArgs ps),
    let input := Invocation.ofInputs ps xs {}
    LLVMCde.compileKernel name p = .ok ir → (ir.check target).isOk = true → input.Fits target.width →
    ∃ f, Semantics.runKernel name p = .ok f ∧ Agrees r (Semantics.applyInputs ps f xs)
      (ir.lower target.width) (.mkSimple name) input target.width

/-- Every successfully compiled standalone kernel also links to its direct semantic function.
This transfers the actual checks on names, dimension slots, references, and binders across backends. -/
theorem runKernel_of_compileKernel {ps : List CdeTop.Param} {r : Cde.Scalar} {name : String}
    {p : CdeTop.Kernel ps r} {ir : Program} (compiled : LLVMCde.compileKernel name p = .ok ir) :
    Semantics.runKernel name p = .ok (Semantics.kernelFunction p) := by
  apply Semantics.runKernel_of_validate
  have same : Semantics.describeKernel p (fun _ => 0) = (p LLVMCde.top).describe :=
    funext (Semantics.describeKernel_eq p (fun _ => 0))
  rw [same]
  exact LLVMCde.validate_of_compileKernel compiled

end Preservation
end LeanGen.LLVM
