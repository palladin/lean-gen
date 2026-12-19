import LeanGen.VerifiedCCde.Preservation.Conditional
import LeanGen.VerifiedCCde.Preservation.WriteBytes
import LeanGen.VerifiedCCde.Preservation.StoreStep

/-! C may delay a scalar assignment. Reinstalling the old byte interval
restores the original memory exactly. Firing the pending store then writes
the same bytes as an immediate assignment. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open VerifiedCC.Spike (AByte)

variable {m : Mem} {blk : VerifiedCC.C.Block} {b off n al : Nat} {bs : List AByte}
    {X : Ctx} {c : Chunk} {v : Val} {fp : Footprint}

theorem restore_interval (length : bs.length = n) :
    Mem.setBytes (Mem.setBytes blk off bs) off (Mem.getBytes blk off n) = blk := by
  cases blk
  simp only [Mem.setBytes, VerifiedCC.C.Block.mk.injEq, and_true, true_and]
  funext j
  simp only [length, Mem.getBytes, List.length_map, List.length_range]
  split
  · rename_i inside
    have le : off ≤ j := inside.1
    have range : j - off < n := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_range range, Nat.add_sub_of_le le]
  · rfl

theorem restore_memory (atBlock : m.blocks b = some blk) (length : bs.length = n) :
    (writeBytes m b off bs).update b
      (Mem.setBytes (Mem.setBytes blk off bs) off (Mem.getBytes blk off n)) = m := by
  rw [restore_interval length]
  simp only [writeBytes, atBlock, Mem.update]
  cases m
  simp only [Mem.mk.injEq, and_true]
  funext d
  split
  · subst d; exact atBlock.symm
  · rfl

private theorem pending_inert (h : Writable m b off c al) :
    Inert X.L X.act m (.pend ⟨b,off,bs,false⟩ (.val v fp)) := by
  have fire (mem : Mem) (ok : Writable mem b off c al) :
      ∃ r mem', Red X (.pend ⟨b,off,bs,false⟩ (.val v fp)) mem r mem' := by
    obtain ⟨_, block, valid, _⟩ := ok
    exact ⟨_, _, .pendFire block valid.2.1⟩
  scalar_inert
  · intro ub
    cases ub with
    | placed more _ stuck => exact stuck (fire _ (h.revealMore more))
    | picked _ hr => simp [RedReadsChar, readTarget] at hr
    | volObj ha | volAgg ha => simp [accessed] at ha
    | nullptrAccess hn => simp [NullptrRedex] at hn
    | bitField _ bf => cases bf
    | volBitField ha => simp [bfAccessed] at ha
    | volVa ha => simp [vaAccessed] at ha
  · exact fun _ => fire _ h

theorem Writable.pending {E : EnvSpec} {log : List Event} {Q : State → Prop} {k : Cont}
    {stk : List Frame} (h : Writable m b off c al)
    (after : Exec X.L E log Q (.stmt .null k X.act stk (writeBytes m b off bs))) :
    Exec X.L E log Q (.expr (.pend ⟨b,off,bs,false⟩ (.val v fp)) .discard k X.act stk m) := by
  let e := RExpr.pend ⟨b,off,bs,false⟩ (.val v fp)
  have safe : ∀ r x t, Plug e r x t → Inert X.L X.act m r := by
    intro _ _ _ hp
    unfold e at hp
    cases hp with
    | here => exact pending_inert (X := X) h
    | pend inner => obtain ⟨rfl,_⟩ := plug_val inner; exact inert_val
  have safeRet : ∀ r x t, PlugRet e r x t → Inert X.L X.act m r := by
    intro _ _ _ hp
    unfold e at hp
    cases hp with
    | here => exact pending_inert (X := X) h
    | pend inner => obtain ⟨rfl,_⟩ := plugRet_val inner; exact inert_val
  obtain ⟨blk, block, ok, _⟩ := h
  have fire : Red X e m (.val v fp) (m.update b (Mem.setBytes blk off bs)) :=
    .pendFire block ok.2.1
  refine .step (step_of_red not_exprConflict_pend rfl .here fire)
    (fun _ _ step => (step_inert safe safeRet not_exprConflict_pend rfl notAsm_discard step).1) ?_
  intro _ step
  obtain ⟨_, _, _, _, _, hp, red, rfl⟩ :=
    step_inert safe safeRet not_exprConflict_pend rfl notAsm_discard step
  unfold e at hp
  cases hp with
  | here =>
    cases red with
    | pendFire hb =>
      change m.blocks b = _ at hb
      rw [block] at hb; cases hb
      rw [writeBytes, block] at after
      exact only_discardV.exec after
  | pend inner => obtain ⟨rfl,_⟩ := plug_val inner; cases red

end LeanGen.VerifiedCCde.Preservation
