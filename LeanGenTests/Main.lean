import LeanGen.LLVM.Toolchain
import LeanGenTests.Differential
import LeanGenTests.Strymonas

set_option autoImplicit false

def main (args : List String) : IO Unit := LeanGen.LLVM.withLLVM `LeanGenTests.Main args do
  match args with
  | [] => LeanGenTests.run
  | [seed] =>
    let some seed := seed.toNat? | throw (IO.userError "Expected a numeric seed")
    LeanGenTests.run seed
  | [seed, count] =>
    let some seed := seed.toNat? | throw (IO.userError "Expected a numeric seed")
    let some count := count.toNat? | throw (IO.userError "Expected a test count")
    LeanGenTests.run seed count
  | _ => throw (IO.userError "Usage: lake test -- [seed [samples-per-kernel]]")
