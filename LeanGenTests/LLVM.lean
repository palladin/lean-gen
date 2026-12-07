import LeanGen.Examples
import LeanGen.Testing.NativeCall
import LeanGen.LLVM.Eval

set_option autoImplicit false

namespace LeanGenTests.LLVM
open LeanGen LeanGen.LLVM

private def sum (n : Nat) (words : Array Eval.Value) : Option (Except Eval.Fault Eval.Value) := do
  let p ← Examples.compileModule.toOption
  let memory := #[Eval.Allocation.input (.scalar .u64) words]
  return (Eval.execute p `sum_of_squares #[.word n, .ptr 0 0] 150 memory).map Prod.fst

#guard sum 0 #[] matches some (.ok (.word 0))
#guard sum 3 #[.word 1, .word 2, .word 3] matches some (.ok (.word 14))
#guard sum 1 #[] matches some (.error (.undefinedBehavior "out-of-bounds memory access"))

private def quotient (a b : Nat) : Option (Except Eval.Fault Eval.Value) := do
  let C := LLVMCde.top
  let proc := C.argBase (k := .i8) "a" fun x => C.argBase "b" fun y =>
    C.procBody (C.ret (C.div x y))
  let p ← (LLVMCde.compileModule (C.define "quotient" proc)).toOption
  return (Eval.execute p `quotient #[.word a, .word b] 40).map Prod.fst

#guard quotient 249 2 matches some (.ok (.word 253))
#guard quotient 128 255 matches some (.ok (.word 128))
#guard quotient 128 0 matches some (.ok (.word 0))

private def narrow (C : CdeTop) : C.Module (CdeTop.Ref C [.base .i8] .u16) := do
  let widen ← C.define "widen" <| C.argBase "x" fun x => C.procBody (C.ret (C.cast .u16 x))
  C.define "forward" <| C.argBase "x" fun x => C.procBody (C.ret (widen x))

-- Calls and definitions both carry the target's narrow-integer extension attributes.
#guard (do
  let p ← (LLVMCde.compileModule (narrow LLVMCde.top)).toOption
  let sysv ← (p.toLLVM ⟨.w64, "x86_64-unknown-linux-gnu"⟩).toOption
  let win ← (p.toLLVM ⟨.w64, "x86_64-pc-windows-msvc"⟩).toOption
  let arm ← (p.toLLVM ⟨.w64, "aarch64-unknown-linux-gnu"⟩).toOption
  return sysv.contains "call zeroext i16 @widen(i8 signext " &&
    win.contains "call i16 @widen(i8 " && arm.contains "define i16 @widen(i8 ") == some true

-- Each call needs a matching definition and each exported link name must be unique.
#guard (do
  let p ← LLVMCde.compileModule (narrow LLVMCde.top)
  return !(Program.toLLVM (p.extract 1 2)).isOk && !(Program.toLLVM (p ++ p)).isOk &&
    !(p.toLLVM (symbol := fun _ => `same)).isOk).toOption == some true

private def sizeLiteral : Except String Function := Build.function "size_literal" .size
  (Build.literal .size (2 ^ 32))

#guard (sizeLiteral >>= fun f => f.toLLVM ⟨.w32, "i386-unknown-none"⟩).isOk == false
#guard (sizeLiteral >>= fun f => f.toLLVM ⟨.w64, "x86_64-unknown-linux-gnu"⟩).isOk

-- The element count fits in 32 bits, but the object would occupy more than INT32_MAX bytes.
private def largeAllocation := Build.function "large_allocation" (.scalar .u8) do
  let _ ← Build.primitive (.alloc (.scalar .u64) (2 ^ 28)) #[]
  Build.literal (.scalar .u8) 0

#guard !(largeAllocation >>= fun f => f.toLLVM ⟨.w32, "i386-unknown-none"⟩).isOk
#guard (largeAllocation >>= fun f => f.toLLVM ⟨.w64, "x86_64-unknown-linux-gnu"⟩).isOk

/-- Link and run an LLVM module whose hosted entry point is supplied by the kernel itself. -/
def checkExecutable : IO Unit := do
  let C := LLVMCde.top
  let program := do
    let square ← C.define "square" (Examples.Procedures.Kernel.square C)
    C.define "main" (C.procBody (C.ret (C.cast .i32 (square (C.lit 7)))))
  let ir ← IO.ofExcept (LLVMCde.compileModule program >>= (·.toLLVM))
  IO.FS.withTempDir fun dir => do
    let source := dir / "kernel.ll"
    let exe := dir / "llvm-kernel"
    IO.FS.writeFile source ir
    let compiler ← Testing.NativeCall.clang
    let args := #["-O2", "-fverify-intermediate-code", source.toString, "-o", exe.toString]
    let out ← IO.Process.output { cmd := compiler, args }
    unless out.exitCode == 0 do throw (IO.userError out.stderr)
    let out ← IO.Process.output {cmd := exe.toString}
    unless out.exitCode == 49 do throw (IO.userError s!"LLVM main returned {out.exitCode}")

end LeanGenTests.LLVM
