import LeanGen.Kraken.Preservation.Read

/-! Read-only array parameters, including arbitrary placement among other parameters. -/

set_option autoImplicit false
namespace LeanGen.AArch64
namespace Preservation

open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)
open KrakenCde (kernelOperations operand expressionAction statementAction resultAction)

variable {env : Dim.Env} {R S : Relation env} {g : World} {s u z : BuildState} {w : Words}
    {σ : Region} {t : Ty} {d : MachineData}

open Std.ExtHashMap

variable {k : Cde.Scalar} {xs : Array k.denote} {addr : UInt64}
    {r : Reg64s} {rest : DataMem} {i : Nat} {args : List Actual}

theorem InputBuffer.focus (h : InputBuffer r k xs addr i args) (pass : Passed r i args) :
    xs.size * (k.width / 8) ≤ 2^64 ∧
    ∃ tail, caller r rest i args = Eq ((packed k xs).At addr.toBitVec) ⋆ tail := by
  induction h with
  | here eq => subst addr; exact ⟨pass.2.2.1,_,rfl⟩
  | base _ ih => exact ih pass.2
  | buffer _ ih =>
    obtain ⟨bound, tail, eq⟩ := ih pass.2.2.2
    exact ⟨bound,_, by rw [caller,eq,sep_comm_l]⟩

theorem packed_len (l : List k.denote) :
    (l.flatMap fun x => Int.toBytes (k.width / 8) (k.toBits x)).length = l.length * (k.width / 8) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons, List.length_append, Int.toBytes_length, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem packed_focus (hi : i < xs.size) (le : xs.size * (k.width/8) ≤ 2^64) :
    ∃ tail, Eq ((packed k xs).At addr.toBitVec) =
      Eq ((Int.toBytes (k.width/8) (k.toBits xs[i])).At
        (addr + (i * (k.width/8)).toUInt64).toBitVec) ⋆ tail := by
  let encode := fun x => Int.toBytes (k.width / 8) (k.toBits x)
  let left := (xs.toList.take i).flatMap encode
  let right := (xs.toList.drop (i+1)).flatMap encode
  have bound : i < xs.toList.length := by simpa
  have eq : packed k xs = left ++ encode xs[i] ++ right := by
    have split : xs.toList = xs.toList.take i ++ xs.toList[i] :: xs.toList.drop (i+1) := by
      rw [List.getElem_cons_drop bound, List.take_append_drop]
    change xs.toList.flatMap encode = _
    conv => lhs; rw [split, List.flatMap_append, List.flatMap_cons, Array.getElem_toList, ← List.append_assoc]
  have size := packed_len (k := k) xs.toList
  change (packed k xs).length = _ at size
  rw [eq, List.length_append, List.length_append, Array.length_toList] at size
  have ll : left.length = i * (k.width/8) := by
    unfold left encode
    rw [packed_len, List.length_take, Nat.min_eq_left (Nat.le_of_lt bound)]
  rw [eq, focus_bytes (Nat.le_trans (Nat.le_of_eq size) le), ll]
  exact ⟨_,rfl⟩

theorem InputBuffer.fetch (input : InputBuffer g.c.initial.regs k xs addr 0 g.args)
    (hi : i < xs.size) :
    Fetch g.c.frame w (addr + (i * (k.width / 8)).toUInt64) (k.width/8) (k.toBits xs[i]).toUInt64 := by
  intro m hm
  obtain ⟨bound, tail, focus⟩ := input.focus (rest := g.rest) g.passed
  obtain ⟨extra, cell⟩ := packed_focus (addr := addr) hi bound
  change m =⋆ cells g.c.frame.start w g.c.frame.count ⋆ g.c.caller at hm
  rw [g.outside, outside, focus, cell, sep_assoc, sep_comm_l (r := extra ⋆ tail), sep_comm_l] at hm
  have fits : k.toBits xs[i] < UInt64.size :=
    Nat.lt_of_lt_of_le (k.toBits_lt _) (Nat.pow_le_pow_right (by decide) (scalarWidth k).2)
  rw [storeValue_bytes, Nat.toUInt64, UInt64.toNat_ofNat_of_lt' fits]
  exact Mem.loadInt_sep _ _ _ _ _ hm (Int.toBytes_length ..) (by have := (scalarWidth k).2; omega)


end Preservation
end LeanGen.AArch64
