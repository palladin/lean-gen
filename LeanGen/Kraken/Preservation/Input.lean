import LeanGen.Kraken.Preservation.Read

/-! Read-only array parameters, including arbitrary placement among other parameters. -/

set_option autoImplicit false
namespace LeanGen.AArch64
namespace Preservation

open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)
open AArch64Cde (kernelOperations operand expressionAction statementAction resultAction)

variable {env : Dim.Env} {R S : Relation env} {g : World} {s u z : BuildState} {w : Words}
    {σ : Region} {t : Ty} {d : MachineData}

open Std.ExtHashMap

variable {i : Nat} {k : Cde.Scalar} {addr : UInt64}

theorem fetch_cell {x : UInt64} {rest : DataMem → Prop}
    (read : g.memory = Eq ((Int.toBytes (k.width/8) x.toNat).At
      (addr + (i * (k.width/8)).toUInt64).toBitVec) ⋆ rest) :
    Fetch g.c.frame w (addr + (i * (k.width / 8)).toUInt64) (k.width/8) x := by
  intro m hm
  change m =⋆ cells g.c.frame.start w g.c.frame.count ⋆ g.c.borrow.attach w g.c.caller at hm
  rw [Borrow.separate, ← sep_assoc, g.outside, read, sep_comm_l (r := rest), sep_comm_l] at hm
  rw [storeValue_bytes]
  exact Mem.loadInt_sep _ _ _ _ _ hm (Int.toBytes_length ..) (by have := (scalarWidth k).2; omega)

end Preservation
end LeanGen.AArch64
