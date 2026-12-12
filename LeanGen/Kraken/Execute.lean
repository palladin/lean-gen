import LeanGen.Kraken.Operations

/-! Bounded execution of the generated instructions using Kraken's machine model.
The external symbols are handled at their call boundary. -/

set_option autoImplicit false

namespace LeanGen.AArch64

/-- Set up a small stack above user memory for concrete model checks. -/
def machine (regs : Reg64s := {}) (memory : DataMem := ∅) (stackBytes : Nat := 4096) : MachineData :=
  { regs := { regs with SP := 0x100000 }
    dmem := Mem.storeBytes memory (.ofNat 64 (0x100000 - stackBytes)) (List.replicate stackBytes 0) }

private def externals : Program :=
  ["abort", "lean_gen_cast", "lean_gen_f32", "lean_gen_f64"].flatMap fun name =>
    [.label name, instr (.RET .X30)]

/-- Step the linked module with one shared fuel budget. The stop address is
outside the program so recursive branches never masquerade as returns. -/
def Module.execute (fs : Module) (entry : String) (data : MachineData) (fuel : Nat) :
    Except String MachineData := do
  fs.check
  unless fs.any (·.name == entry) do throw s!"Unknown procedure '{entry}'"
  let p := fs.program ++ externals
  let exe := Program.fakeLayout p
  let labels := exe.labels
  let some pc := labels.label? entry | throw "Missing entry point"
  let stop := exe.addrOf p.length
  let mut state : MachineState := ⟨{ data with regs := { data.regs with X30 := stop.toUInt64 } }, pc⟩
  let abort := labels.label? "abort"
  let cast := labels.label? "lean_gen_cast"
  let f32 := labels.label? "lean_gen_f32"
  let f64 := labels.label? "lean_gen_f64"
  for _ in [0:fuel] do
    if state.pc == stop then return state.data
    if some state.pc == abort then throw "aborted"
    let r := state.data.regs
    let helper := if some state.pc == cast then some Runtime.cast
      else if some state.pc == f32 then some Runtime.f32
      else if some state.pc == f64 then some Runtime.f64 else none
    if let some f := helper then
      state := { state with data.regs.X0 := f r.X0 r.X1 r.X2 }
    state ← (Executable.step exe state .done).run (hash r)
  if state.pc == stop then return state.data
  throw "out of fuel"

end LeanGen.AArch64
