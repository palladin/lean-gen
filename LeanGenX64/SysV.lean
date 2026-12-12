module

public import Kraken.Tactics
public import Kraken.X64.Sep
public import Kraken.X64.OmniSemantics
public import Kraken.X64.SysV

set_option autoImplicit false

namespace LeanGen.X64
open Kraken.X64

/-- A unary System V procedure requiring no extra stack. The caller supplies
an arbitrary memory frame and the return address at the top of the stack. -/
@[expose] public def Implements (p : Program) (entry : String) (spec : UInt64 → UInt64) : Prop :=
  ∃ h : entry ∈ Kraken.Program.labels p, ∀ [Kraken.WellFormedLayout p]
    (x : UInt64) (R : Mem 64 → Prop) (ra : Int64),
    CallSpec p entry ra
      (fun t => SysV.Call 0 R ra t ∧ SysV.ArgU64 t x.toBitVec)
      (fun t s => SysV.Ret 0 R ra t s ∧ SysV.RetU64 s (spec x).toBitVec) h

end LeanGen.X64
