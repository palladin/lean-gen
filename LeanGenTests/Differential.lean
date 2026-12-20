import Lean.Elab.Command
import LeanGen.Testing.Differential

/-! Exercise the test harness with a deliberately faulty batch, including failure reporting. -/

set_option autoImplicit false

namespace LeanGenTests.Differential
open LeanGen.Testing

private def faulty : Differential Nat Nat Nat Nat where
  spec := id
  adapter := ⟨id, Except.ok⟩
  invokeMany xs := pure (xs.map fun x => if x >= 2 then 0 else x)

run_cmd do
  let cfg : Configuration := { numTests := 0 }
  let ok ← faulty.run cfg #[0, 1, 0]
  unless ok.checked == 3 && ok.failure.isNone do
    throwError "Expected three successful comparisons"
  let bad ← faulty.run cfg #[1, 8, 7]
  unless bad.checked == 2 && bad.shrinks == 2 && bad.failure.map (·.input) == some 2 do
    throwError "Shrinking 8 to 4 to 2 should leave the initial comparison count at two"
  let limited ← faulty.run { cfg with maxShrinks := 1 } #[8]
  unless limited.shrinks == 1 && limited.failure.map (·.input) == some 4 do
    throwError "A single shrink should stop at 4"
  let truncated := { faulty with invokeMany := fun _ => pure #[] }
  if (← (truncated.run cfg #[1]).toBaseIO).isOk then
    throwError "A truncated batch must be a transport error"
  let rejected := { faulty with adapter := ⟨id, fun _ => .error "invalid result"⟩ }
  let first ← rejected.run { cfg with maxShrinks := 0 } #[3, 4]
  unless first.checked == 1 && first.failure.map (·.input) == some 3 do
    throwError "An output conversion failure should count the failing input once"

end LeanGenTests.Differential
