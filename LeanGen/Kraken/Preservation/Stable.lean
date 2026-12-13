import LeanGen.Kraken.Preservation.Statement

/-! Liveness of lexical variables and local arrays under temporary allocation. -/

set_option autoImplicit false
namespace LeanGen.AArch64
namespace Preservation

open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)
open AArch64Cde (kernelOperations operand expressionAction statementAction resultAction)

variable {env : Dim.Env} {R S : Relation env} {g : World} {s u z : BuildState} {w : Words}
    {σ : Region} {t : Ty} {d : MachineData}

variable {w' w'' : Words} {v : Slot} {raw : UInt64} {st : σ.denoteIn env}

theorem extent_array (env : Dim.Env) (n : Dim) (t : Ty) :
    extent env (.array n t) = n.eval env * extent env t := by
  simp only [extent, cellCount, leafType, Nat.mul_assoc]

theorem inline_extent (env : Dim.Env) (h : Cde.FieldType t) :
    extent env t ≤ t.recordWords * 8 := by
  rw [extent, inline_count env h]
  exact Nat.mul_le_mul_left _ (Native.NativeType.bytes_le_word _)

theorem extent_member (env : Dim.Env) (name : String) (t u : Ty) :
    extent env (.member name t u) = t.recordWords * 8 + u.recordWords * 8 :=
  Nat.add_mul ..

theorem Stored.stable {x : t.denoteIn env} {off : Nat}
    (val : Stored env g w t x off) (base : Cde.IsBase t)
    (keep : ∀ i, i < extent env t → w' ((off+i)/8) = w ((off+i)/8)) :
    Stored env g w' t x off := by
  induction base generalizing off with
  | @array n t _ ih =>
    rw [Stored]
    intro i
    apply ih (val i)
    intro j lt
    rw [Nat.add_assoc]
    apply keep
    rw [extent_array]
    have := Nat.mul_le_mul_right (extent env t) i.isLt
    rw [Nat.succ_mul] at this
    omega
  | recordEnd => trivial
  | member a b _ _ ih jh =>
    rw [extent_member] at keep
    have := inline_extent env a
    have := inline_extent env b
    refine ⟨ih val.1 (fun i lt => keep i (by omega)), jh val.2 ?_⟩
    intro i lt
    rw [Nat.add_assoc]
    exact keep _ (by omega)
  | scalar k =>
    have pos : 0 < extent env (.scalar k) := by
      cases k with
      | int i => cases i <;> exact of_decide_eq_true rfl
      | _ => exact of_decide_eq_true rfl
    have eq := keep 0 pos
    rw [Nat.add_zero] at eq
    simp only [Stored, Encoded, localBytes, eq]
    exact val
  | index | bool | fin | ptr =>
    have eq := keep 0 (by exact of_decide_eq_true rfl)
    rw [Nat.add_zero] at eq
    simp only [Stored, Encoded, localBytes, eq]
    exact val

theorem Kept.trans (h : Kept s w w') (sz : s.size ≤ u.size) (k : Kept u w' w'') :
    Kept s w w'' := fun i hi => (k i (hi.imp_left (fun h => Nat.lt_of_lt_of_le h sz))).trans (h i hi)

theorem Holds.kept (h : Holds g.c w v raw) (early : Earlier s v) (keep : Kept s w w') :
    Holds g.c w' v raw := by
  cases h with
  | lit fit => exact .lit fit
  | addr => exact .addr
  | @slot i hi =>
    rw [← keep i (.inl early)]
    exact .slot hi

theorem Active.kept (h : Active env g w σ st) (ctx : Scope g R s) (keep : Kept s w w') :
    Active env g w' σ st := by
  induction σ using depth.induct with
  | case1 => contradiction
  | case2 => trivial
  | case3 cell parent ih =>
    obtain ⟨prior, val, order, align, fits, owned, live, base⟩ := h
    exact ⟨ih prior, val.stable base.1 (fun i hi => keep _ (ctx.allocated (owned i hi))),
      order, align, fits, owned, live, base⟩

theorem Bindings.kept (h : Bindings g R w) (ctx : Scope g R s) (keep : Kept s w w') :
    Bindings g R w' where
  value := by
    intro σ t a b bound
    obtain ⟨x, i, eq, slot, protectedSlot, raw, read, val⟩ := h.value bound
    obtain ⟨v, action, early⟩ := ctx.vars bound
    have hv : i = v := congrArg (fun p : Build Slot =>
      ((p.run s).toOption.map Prod.fst).getD default) (slot.symm.trans action)
    subst i
    exact ⟨x, v, eq, slot, protectedSlot, raw, read.kept early keep, val⟩
  linked := h.linked

theorem Dims.kept (h : Dims env g s.dimensions w) (ctx : Scope g R s) (keep : Kept s w w') :
    Dims env g s.dimensions w' := by
  intro i v found
  obtain ⟨safe, raw, read, val⟩ := h i v found
  exact ⟨safe, raw, read.kept (ctx.dims found) keep, val⟩

theorem State.kept {d' : MachineData} (h : State g R s σ st w d)
    (ctx : Scope g R s) (keep : Kept s w w') (inside : g.c.inside d') (store : g.c.storage w' d') :
    State g R s σ st w' d' :=
  ⟨inside, store, h.2.2.1.kept ctx keep, h.2.2.2.1.kept ctx keep, h.2.2.2.2.kept ctx keep⟩

theorem Expression.weaken {a : (Semantics.kernelOperations env).Exp σ t}
    {b : kernelOperations.Exp σ t} {cell : Ty} (e : Expression R a b) :
    Expression R ((Semantics.kernelOperations env).weaken (τ := cell) a)
      (kernelOperations.weaken b) := by
  constructor
  intro g s u v ctx built placed lev st w d hd
  have bound : depth σ ≤ g.level := Nat.le_trans (Nat.le_succ _) lev
  obtain ⟨inside, storage, binds, dims, stack⟩ := hd
  refine (e.run ctx built placed bound st.2 w d ⟨inside, storage, binds, dims, stack.1⟩).weaken ?_
  rintro x q ⟨pc, w', state, keep, early, rep⟩
  exact ⟨pc, w', ⟨state.1, state.2.1, state.2.2.1, state.2.2.2.1, stack.kept ctx keep⟩,
    keep, early, rep⟩

end Preservation
end LeanGen.AArch64
