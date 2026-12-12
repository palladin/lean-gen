import LeanGenX64.Layout

/-! Concrete execution of the same x86-64 instructions sent to Kraken's printer.
A helper supplies its result in rax and Kraken executes the return instruction,
including the load of the return address from the stack. -/

set_option autoImplicit false

namespace LeanGen.X64

private def initial (input : Call) (ra : Int64) : Except String MachineData := do
  let a := input.args
  if a.size > 8 then throw "Too many x86-64 arguments"
  if bufferBase.toNat + input.bytes.size + input.stackBytes + 8 > 0x100000 then
    throw "The input and stack do not fit in the model's address space"
  let regs : Reg64s := {
    rdi := a[0]?.getD 0, rsi := a[1]?.getD 0, rdx := a[2]?.getD 0, rcx := a[3]?.getD 0
    r8 := a[4]?.getD 0, r9 := a[5]?.getD 0, rsp := 0xffff8
    rbp := 1, rbx := 2, r12 := 3, r13 := 4, r14 := 5, r15 := 6 }
  let mem := Mem.storeBytes (input.bytes.toList.At bufferBase.toBitVec)
    (regs.rsp.toBitVec - .ofNat 64 input.stackBytes) (List.replicate input.stackBytes 0)
  let mut mem := Mem.storeInt mem regs.rsp.toBitVec 8 ra.toInt
  for i in [6:a.size] do
    mem := Mem.storeInt mem (.ofNat 64 (0x100000 + (i - 6) * 8)) 8 a[i]!.toNat
  return { regs, dmem := mem }

private def finish (before after : MachineData) (size : Nat) : Except String Outcome := do
  let r := after.regs
  let b := before.regs
  unless r.rsp == b.rsp + 8 && r.rbp == b.rbp && r.rbx == b.rbx &&
      r.r12 == b.r12 && r.r13 == b.r13 && r.r14 == b.r14 && r.r15 == b.r15 do
    throw "Kernel did not restore the System V stack or saved registers"
  let some bytes := Mem.loadBytes after.dmem bufferBase.toBitVec size
    | throw "Inaccessible output buffer"
  return .returned r.rax bytes.toArray

/-- The runtime replaces the arithmetic at a helper boundary. Kraken's RET
semantics read and pop the return address pushed by the actual CALL. -/
def helperReturn (exe : Executable) (s : MachineState) (fn : UInt64 → UInt64 → UInt64 → UInt64) : Effects :=
  letI := exe.labels
  let r := s.data.regs
  let d := {s.data with regs.rax := fn r.rdi r.rsi r.rdx}
  (Instr.regular .W64 .W64 .ret).interp d ⟨s.pc, s.pc+1⟩
    (fun u => .done ⟨u,s.pc+1⟩) (fun pc u => .done ⟨u,pc⟩)

/-- All host entry addresses are looked up once per invocation. The return
address follows the abort label and its guard word in `boundaries`. -/
structure Runner where
  exe : Executable
  stop : Int64
  abort : Option Int64
  cast : Option Int64
  f32 : Option Int64
  f64 : Option Int64

namespace Runner

def make (exe : Executable) (endIndex : Nat) : Runner :=
  let labels := exe.labels
  ⟨exe, exe.addrOf (endIndex + 2), labels.label? "abort", labels.label? "lean_gen_cast",
    labels.label? "lean_gen_f32", labels.label? "lean_gen_f64"⟩

def next (r : Runner) (s : MachineState) : Except String MachineState :=
  let regs := s.data.regs
  let helper := if r.cast = some s.pc then some Runtime.cast
    else if r.f32 = some s.pc then some Runtime.f32
    else if r.f64 = some s.pc then some Runtime.f64 else none
  match helper with
  | some f =>
    if regs.rsp.toBitVec.toNat % 16 = 8 then (helperReturn r.exe s f).run (hash regs)
    else .error "Misaligned helper call"
  | none => (Executable.step r.exe s .done).run (hash regs)

/-- Fuel counts steps. Observing a return or an abort costs no additional
step, including when the preceding instruction used the last unit of fuel. -/
def run (r : Runner) (s : MachineState) (fuel : Nat) : Except String MachineData :=
  if s.pc = r.stop then .ok s.data
  else if r.abort = some s.pc then .error "aborted"
  else match fuel with
    | 0 => .error "out of fuel"
    | n + 1 => match r.next s with
      | .error msg => .error msg
      | .ok t => r.run t n

/-- Resolve an exported label in the same image used by instruction dispatch. -/
def execute (r : Runner) (entry : String) (data : MachineData) (fuel : Nat) :
    Except String MachineData := do
  let some pc := r.exe.labels.label? entry | throw "Missing entry point"
  r.run ⟨data,pc⟩ fuel

end Runner

/-- Execute from an existing machine state, including the return address on
the stack. The concrete input adapter below constructs that state. -/
def executeProgram (code : Program) (entry : String) (data : MachineData) (fuel : Nat) :
    Except String MachineData :=
  let exe := Program.fakeLayout (code ++ boundaries)
  (Runner.make exe code.length).execute entry data fuel

/-- Each instruction consumes one unit of fuel, including each helper return. -/
def run (code : Program) (input : Call) : Except String Outcome := do
  let exe := Program.fakeLayout (code ++ boundaries)
  let r := Runner.make exe code.length
  let before ← initial input r.stop
  match r.execute input.entry before input.fuel with
  | .ok after => finish before after input.bytes.size
  | .error "aborted" => return .aborted
  | .error "out of fuel" => return .outOfFuel
  | .error msg => throw msg

end LeanGen.X64
