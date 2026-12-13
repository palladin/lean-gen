import LeanGen.Kraken.Build

/-! A leaf procedure for unsigned 64-bit words. X0 counts the remaining
elements, X1 advances through the array and X2 contains the running sum. -/

set_option autoImplicit false

namespace LeanGenTests.Fixtures.SumOfSquares.Optimized
open LeanGen.AArch64 Kraken.AArch64.Parser

def program : Program := ⸨prog|
sum_squares_fast:
  mov x2, #0
  cbz x0, .L_fast_done
.L_fast_loop:
  ldr x3, [x1], #8
  madd x2, x3, x3, x2
  subs x0, x0, #1
  b.ne .L_fast_loop
.L_fast_done:
  mov x0, x2
  ret⸩

def function : Function :=
  ⟨"sum_squares_fast", ⟨#[.size, .ptr], .scalar .u64⟩, program, #[]⟩

theorem checked : Module.check #[function] = .ok () := by rfl'

end LeanGenTests.Fixtures.SumOfSquares.Optimized
