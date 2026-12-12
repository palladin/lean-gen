module

public import Kraken.AArch64.OmniSemantics
public import Kraken.AArch64.Parser
public import Kraken.AArch64.Print
public import Kraken.Tactics

namespace LeanGen.AArch64

/-- Return to the address in x30 with the specified result in x0, preserving all other
modeled registers, flags and memory. This holds for every well-formed layout. -/
@[expose] public def Implements (p : Program) (entry : String) (spec : UInt64 → UInt64) : Prop :=
  ∃ h : entry ∈ Kraken.Program.labels p, ∀ [Kraken.WellFormedLayout p] (ra : Int64),
    CallSpec p entry ra (fun t => t.regs.X30.toBitVec = ra.toBitVec)
      (fun t s => s = { t with regs := { t.regs with X0 := spec t.regs.X0 } }) h

end LeanGen.AArch64
