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

def leaf? (d : Definition) : Option Function := do
  let ⟨name, [.base .u64], .u64, .app (.op "argBase") (.app (.op "body") (.app (.op "ret") e))⟩ := d
    | failure
  let code := .label name :: (← Leaf.unary e) ++ [instr (.RET .X30)]
  return ⟨name, ⟨#[.scalar .u64], .scalar .u64⟩, code, #[]⟩

end LeanGen.AArch64
