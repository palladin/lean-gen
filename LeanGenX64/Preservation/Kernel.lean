import LeanGenX64.Preservation.Load

/-! Procedure contracts use the actual Kraken System V call and return
conditions. The external runtime supplies only the named numeric helpers. -/

set_option autoImplicit false
namespace LeanGen.X64.Preservation
open Kraken.X64.SysV Kraken.Stack Std.ExtHashMap
open CdeTop (Param ProcArgs)

def callOp (name : String) := Frame.op (.call (rel name))

def helper (m : Image) (bytes : Nat) (name : String) (fn : UInt64 → UInt64 → UInt64 → UInt64) : Prop :=
  ∀ i, m.program[i]? = some (callOp name) →
  ∃ j, m.program[j]? = some (.label name) ∧
  ∀ (R : DataMem → Prop) (t : MachineData), Kraken.X64.SysV.Call (bytes-8) R (m.pc (i+1)) t →
    Eventually m.step (fun q => q.pc = m.pc (i+1) ∧ Ret (bytes-8) R (m.pc (i+1)) t q.data ∧
      q.data.regs.rax = fn t.regs.rdi t.regs.rsi t.regs.rdx) (m.atPC j t)

/-- The top word of the extra stack holds the return address pushed by CALL. -/
structure RuntimeLinked (m : Image) (bytes : Nat) : Prop where
  room : 8 ≤ bytes
  fit : bytes ≤ 2^64
  abort : callOp "abort" ∈ m.program → "abort" ∈ Kraken.Program.labels m.program
  cast : helper m bytes "lean_gen_cast" Runtime.cast
  f32 : helper m bytes "lean_gen_f32" Runtime.f32
  f64 : helper m bytes "lean_gen_f64" Runtime.f64

def arity : List Param → Nat
  | [] => 0
  | .base _ :: ps => arity ps + 1
  | .array _ :: ps => arity ps + 2

def callBytes (n : Nat) := if n ≤ 6 then 8 else 24

/-- Argument registers after the stack argument loads of the prologue. -/
def given (n : Nat) (t : MachineData) (x y : UInt64) :=
  (Frame.incoming n t x y t.dmem).regs

def Callee (m : Image) (bytes : Nat) (name : String) (ps : List Param) (k : Cde.Scalar)
    (source : ProcArgs ps → Except Semantics.Fault k.denote) : Prop :=
  ∃ idx : Nat, m.program[idx]? = some (.label name) ∧
  callBytes (arity ps) ≤ bytes ∧
  ∀ (xs : ProcArgs ps) (d : MachineData) (x y : UInt64) (ra : Int64) (P : DataMem → Prop),
    let n := arity ps
    let frame := Frame.Arguments n d x y P
    Conforms (given n d x y) P 0 (actuals ps xs) →
    Kraken.X64.SysV.Call (bytes-callBytes n) frame ra d →
    Observes m (source xs) (fun v q =>
      q.pc = ra ∧ Ret (bytes-callBytes n) frame ra d q.data ∧ Admissible (.scalar k) q.data.regs.rax ∧
        Runtime.decode k q.data.regs.rax = v) (m.atPC idx d)

/-- The caller may reserve more stack and may place other code around the
module. The runtime allowance is independent of the application stack. -/
def ModuleAgrees (program : Program) (need : Nat) (name : String) (ps : List Param) (r : Cde.Scalar)
    (source : ProcArgs ps → Except Semantics.Fault r.denote) : Prop :=
  ∀ (m : Image) (front tail : Program), m.program = front ++ program ++ tail →
  ∀ (extra bytes : Nat), RuntimeLinked m extra → need + extra ≤ bytes → bytes ≤ 2^64 →
    Callee m bytes name ps r source

end LeanGen.X64.Preservation
