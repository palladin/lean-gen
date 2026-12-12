import LeanGen.Kraken.Operations

/-! Bounded execution of the generated instructions using Kraken's machine model.
The external symbols are handled at their call boundary. -/

set_option autoImplicit false

namespace LeanGen.AArch64

/-- Set up a small stack above user memory for concrete model checks. -/
def machine (regs : Reg64s := {}) (memory : DataMem := ∅) (stackBytes : Nat := 4096) : MachineData :=
  { regs := { regs with SP := 0x100000 }
    dmem := Mem.storeBytes memory (.ofNat 64 (0x100000 - stackBytes)) (List.replicate stackBytes 0) }

/-- All host entry addresses are looked up once per invocation. The return
address follows the abort label and its guard word in `runtimeStubs`. -/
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

def enter (data : MachineData) (ra : Int64) : MachineData :=
  { data with regs := { data.regs with X30 := ra.toUInt64 } }

/-- A numeric helper consumes one step and returns through the link register.
All ordinary instructions use Kraken's step and concrete effects evaluator. -/
def next (r : Runner) (s : MachineState) : Except String MachineState :=
  let regs := s.data.regs
  let helper := if r.cast = some s.pc then some Runtime.cast
    else if r.f32 = some s.pc then some Runtime.f32
    else if r.f64 = some s.pc then some Runtime.f64 else none
  match helper with
  | some f =>
    let value := f regs.X0 regs.X1 regs.X2
    .ok ⟨{ s.data with regs := { regs with X0 := value } }, regs.X30.toInt64⟩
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

end Runner

/-- Step the linked module with one shared fuel budget across all calls. -/
def Module.execute (fs : Module) (entry : String) (data : MachineData) (fuel : Nat) :
    Except String MachineData := do
  fs.check
  unless fs.any (·.name == entry) do throw s!"Unknown procedure '{entry}'"
  let code := fs.program
  let exe := Program.fakeLayout (code ++ runtimeStubs)
  let some pc := exe.labels.label? entry | throw "Missing entry point"
  let r := Runner.make exe code.length
  r.run ⟨Runner.enter data r.stop, pc⟩ fuel

end LeanGen.AArch64
