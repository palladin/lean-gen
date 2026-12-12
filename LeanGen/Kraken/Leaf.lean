import LeanGen.Kraken.Build

set_option autoImplicit false

namespace LeanGen.AArch64
open CdeTop.Link

/-- Every accepted expression consumes the argument in x0 and leaves its result in x0.
The recorded callee body is closed over its own argument, so it can run directly after
the argument expression. All supported expressions are pure. -/
def Leaf.unary : Term → Option Program
  | .var 0 => pure []
  | .app (.app (.app (.op "mul") (.ty (.scalar .u64))) lhs) rhs => do
    unless lhs == rhs do failure
    return (← Leaf.unary lhs) ++ [instr (.MADD .X0 .X0 .X0 .XZR)]
  | .app (.app (.app (.op "add") (.ty (.scalar .u64))) x)
      (.app (.app (.op "lit") (.ty (.scalar .u64))) (.number n)) => do
    unless n < 4096 do failure
    return (← Leaf.unary x) ++ [instr (.ADD_e .X0 .X0 (.imm ⟨.int64 (.ofNat n), .S0⟩))]
  | .app (.reference _ [.base .u64] .u64
      (.app (.op "argBase") (.app (.op "body") (.app (.op "ret") body)))) arg => do
    return (← Leaf.unary arg) ++ (← Leaf.unary body)
  | _ => failure

def Leaf.candidate? (d : Definition) : Option Function := do
  let ⟨name, [.base .u64], .u64, .app (.op "argBase") (.app (.op "body") (.app (.op "ret") e))⟩ := d
    | failure
  let code := .label name :: (← Leaf.unary e) ++ [instr (.RET .X30)]
  return ⟨name, ⟨#[.scalar .u64], .scalar .u64⟩, code, #[]⟩

/-- A selected leaf can be emitted as a standalone function. Check the
final size after inlining, which can duplicate a callee's instructions. -/
def leaf? (d : Definition) : Option Function :=
  (Leaf.candidate? d).filter fun f => (Module.check #[f]).isOk

theorem Leaf.check_of_selected {d : Definition} {f : Function} (h : leaf? d = some f) :
    Module.check #[f] = .ok () := by
  have checked := (Option.filter_eq_some_iff.mp h).2
  cases h : Module.check #[f] with
  | error msg => rw [h] at checked; contradiction
  | ok u => cases u; rfl

theorem Leaf.of_selected {d : Definition} {f : Function} (h : leaf? d = some f) :
    candidate? d = some f ∧ CodeLayout.Checked f.code := by
  refine ⟨(Option.filter_eq_some_iff.mp h).1, ?_⟩
  simpa [Module.program] using Module.checked_layout (check_of_selected h)

/-- Recover the entry label, signature and instructions from a successful
selection without exposing the layout check to the execution proof. -/
theorem Leaf.selected_code {name : String} {ps : List CdeTop.Param} {k : Cde.Scalar}
    {t : Term} {f : Function} (h : leaf? ⟨name, ps, k, t⟩ = some f) :
    ps = [.base .u64] ∧ k = .u64 ∧ f.name = name ∧ ∃ e code,
      t = .app (.op "argBase") (.app (.op "body") (.app (.op "ret") e)) ∧
      unary e = some code ∧ f.code = .label name :: (code ++ [instr (.RET .X30)]) := by
  have chosen := (of_selected h).1
  unfold candidate? at chosen
  split at chosen
  · rename_i defn name' e eq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := Definition.mk.inj eq
    obtain ⟨code, compiled, built⟩ := Option.bind_eq_some_iff.mp chosen
    obtain rfl := Option.some.inj built
    exact ⟨rfl, rfl, rfl, _, code, rfl, compiled, rfl⟩
  · contradiction

end LeanGen.AArch64
