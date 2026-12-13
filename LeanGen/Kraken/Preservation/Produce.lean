import LeanGen.Kraken.Preservation.Expression

/-! Temporary results and operational composition of strict unary and binary expressions. -/

set_option autoImplicit false
namespace LeanGen.AArch64
namespace Preservation

open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)
open AArch64Cde (kernelOperations operand expressionAction statementAction resultAction)

variable {env : Dim.Env} {R S : Relation env} {g : World} {s u z : BuildState} {w : Words}
    {σ : Region} {t : Ty} {d : MachineData}

/-- A result can occupy a fresh slot or reuse an earlier protected operand.
It may not point at a word belonging to a mutable variable. -/
def Produced (g : World) (s u : BuildState) (w : Words) (out : Slot) (raw : UInt64)
    (d : MachineData) : Prop :=
  g.c.inside d ∧ Earlier u out ∧ Protected g out ∧
    ∃ w', g.c.storage w' d ∧ Kept s w w' ∧ Holds g.c w' out raw

def Produces (g : World) (s : BuildState) (w : Words) (act : Build Slot) (raw : UInt64) : Prop :=
  ∀ {out u}, act.run s = .ok (out,u) → Placed g u →
    Simulates g.image g.origin s u (.ok ()) (fun d => g.c.inside d ∧ g.c.storage w d)
      (fun _ => Produced g s u w out raw)

def Operand (g : World) (s : BuildState) (w : Words) (v : Slot) (raw : UInt64) : Prop :=
  Earlier s v ∧ Protected g v ∧ Holds g.c w v raw

theorem Operand.keep {v : Slot} {raw : UInt64} {w' : Words}
    (h : Operand g s w v raw) (e : Extends s u) (k : Kept s w w') : Operand g u w' v raw :=
  ⟨h.1.mono e.size, h.2.1, h.2.2.kept h.1 k⟩

theorem Operand.pure {v : Slot} {raw : UInt64} (h : Operand g s w v raw) :
    Produces g s w (pure v) raw := by
  intro out u run _
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj run)
  exact Simulates.pure fun _ hd => ⟨hd.1, h.1, h.2.1, w, hd.2, fun _ _ => rfl, h.2.2⟩

theorem reserve_word {off : Nat} (h : (Build.reserve 8).run s = .ok (off, u)) :
    off = s.size ∧ u = {s with size := s.size + 8} := by
  simp [Build.reserve] at h
  split at h
  · contradiction
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨rfl,rfl⟩

theorem save_exec {out : Slot} {x : XReg}
    (built : (Build.save x).run s = .ok (out,u)) (ctx : Scope g R s) (placed : Placed g u)
    (inside : g.c.inside d) (storage : g.c.storage w d) :
    Eventually g.image.step (At g.image g.origin u (Produced g s u w out (word d.regs x)))
      (g.image.atPC (pos g.origin s) d) := by
  unfold Build.save at built
  obtain ⟨off, a, reserve, save⟩ := Build.bind_ok built
  obtain ⟨rfl,rfl⟩ := reserve_word reserve
  let slot := s.size/8
  let after := {s with size := s.size + 8}
  let store := instr (.STR (reg x) (mem .SP s.size))
  have eq : (.ok (LeanGen.Native.Slot.stack s.size, push after store) : Except String (Slot × BuildState)) =
      .ok (out,u) := save
  cases eq
  have align : slot*8 = s.size := by unfold slot; have := ctx.aligned; omega
  have room : slot < g.c.capacity := by
    have := g.c.space
    have size : s.size + 8 ≤ g.c.final.size := placed.2
    omega
  have free : ¬g.mutableWord slot := by
    intro h
    have := g.c.space
    have := ctx.allocated h
    omega
  let post := At g.image g.origin (push after store)
    (Produced g s (push after store) w (.stack s.size) (word d.regs x))
  suffices Reaches g.image.program g.c.frame post (pos g.origin after)
      d.regs d.status w from g.image.lift (this _ storage.1)
  refine Reaches.str (reg x) .SP _ slot placed.1.last (Reaches.aligned_sp ?_)
    (Nat.lt_trans room (Nat.lt_add_of_pos_right (by decide))) ?_ ?_
  · rw [inside.2.1]
    exact g.c.alignment.2.2
  · change d.regs.SP.toBitVec + _ = _
    rw [inside.2.1, wordAddr, align]
    rfl
  intro mem hm
  let v := word d.regs x
  let w' := w.set slot v
  have fp : w' g.c.capacity = g.c.initial.regs.X29 := by
    simp [w', Words.set, Nat.ne_of_gt room, storage.2.1]
  have lr : w' (g.c.capacity+1) = g.c.initial.regs.X30 := by
    simp [w', Words.set, show g.c.capacity+1 ≠ slot by omega, storage.2.2]
  apply Eventually.done
  refine ⟨?_, ⟨⟨w', hm, fp, lr⟩, inside.2⟩, show s.size < s.size + 8 by omega, free,
    w', ⟨hm, fp, lr⟩, ?_, ?_⟩
  · rw [pos_push]
  · intro j hj
    have := g.c.space
    exact ite_eq_right (by omega)
  · have eq : w' slot = v := ite_eq_left rfl
    have read := Holds.slot (c := g.c) (w := w') room
    rw [align, eq] at read
    exact read


theorem Raw.contents {x : t.denoteIn env} {raw : UInt64} (h : Raw env g t x raw) :
    Contents env g w t x raw := by
  cases t with
  | array | member | recordEnd => exact Or.inl h
  | _ => exact h

theorem Contents.raw [h : Cde.ByValue t] {x : t.denoteIn env} {raw : UInt64}
    (val : Contents env g w t x raw) : Raw env g t x raw := by
  cases h <;> exact val

theorem Read.returned {st : σ.denoteIn env} {v : Slot} {raw : UInt64}
    {x : t.denoteIn env} {mid : BuildState} {w' : Words} {d' : MachineData}
    (ctx : Scope g R s) (first : State g R s σ st w d)
    (e : Extends s mid) (kept : Kept s w w')
    (h : Produced g mid u w' v raw d') (rep : Raw env g t x raw) :
    Read g R s u σ t st w v x d' := by
  obtain ⟨ins, early, safe, w'', store, keep, bits⟩ := h
  have preserve := kept.trans e.size keep
  exact ⟨w'', first.kept ctx preserve ins store, preserve, early, safe, raw, bits, rep.contents⟩

theorem Expression.binary {l r : Ty} [Cde.ByValue l] [Cde.ByValue r]
    {a : (Semantics.kernelOperations env).Exp σ l} {b : kernelOperations.Exp σ l}
    {x : (Semantics.kernelOperations env).Exp σ r} {y : kernelOperations.Exp σ r}
    {f : (Semantics.kernelOperations env).Exp σ t} {k : kernelOperations.Exp σ t}
    (da : Derives R (.exp σ l) a b) (dx : Derives R (.exp σ r) x y)
    (left : Expression R a b) (right : Expression R x y)
    (op : l.denoteIn env → r.denoteIn env → t.denoteIn env)
    (act : Slot → Slot → Build Slot)
    (sem : ∀ st, f st = do return op (← a st) (← x st))
    (code : expressionAction k = do act (← expressionAction b) (← expressionAction y))
    (forward : ∀ i j, Forward (act i j))
    (lower : ∀ {g : World} {s : BuildState} {w i j z z' d e}, Scope g R s →
      Operand g s w i z → Operand g s w j z' → Raw env g l d z → Raw env g r e z' →
      ∃ v, Raw env g t (op d e) v ∧ Produces g s w (act i j) v) :
    Expression R f k := by
  constructor
  intro g s u out ctx built placed lev st w d pre
  rw [code] at built
  obtain ⟨i, m, lRun, rest⟩ := Build.bind_ok built
  obtain ⟨j, n, rRun, make⟩ := Build.bind_ok rest
  have e := ctx.expr da lRun
  have h := ctx.expr dx rRun
  have pn := placed.before (forward i j make)
  rw [sem]
  refine (left.run ctx lRun (pn.before h) lev st w d pre).bind ?_
  intro a q hq
  apply At.cases hq
  rintro d' ⟨w', state, keep, early, safe, z, read, val⟩
  refine (right.run (ctx.advance e) rRun pn lev st w' d' (state.change e.dims)).bind ?_
  intro x r hr
  apply At.cases hr
  rintro d'' ⟨w'', state', keep', early', safe', z', read', val'⟩
  have first : Operand g m w' i z := ⟨early, safe, read⟩
  obtain ⟨v, raw, produced⟩ := lower (ctx.advance (e.trans h)) (first.keep h keep')
    ⟨early', safe', read'⟩ val.raw val'.raw
  refine eventually_weaken _ _ _ _ ?_ (produced make placed d'' ⟨state'.1, state'.2.1⟩)
  rintro q ⟨pc, post⟩
  exact ⟨pc, Read.returned ctx pre (e.trans h) (keep.trans e.size keep') post raw⟩

theorem Expression.unary {l : Ty} [Cde.ByValue l]
    {a : (Semantics.kernelOperations env).Exp σ l} {b : kernelOperations.Exp σ l}
    {f : (Semantics.kernelOperations env).Exp σ t} {k : kernelOperations.Exp σ t}
    (da : Derives R (.exp σ l) a b) (arg : Expression R a b)
    (op : l.denoteIn env → t.denoteIn env) (act : Slot → Build Slot)
    (sem : ∀ st, f st = do return op (← a st))
    (code : expressionAction k = expressionAction b >>= act)
    (forward : ∀ i, Forward (act i))
    (lower : ∀ {g : World} {s : BuildState} {w i z d}, Scope g R s →
      Operand g s w i z → Raw env g l d z →
      ∃ v, Raw env g t (op d) v ∧ Produces g s w (act i) v) :
    Expression R f k := by
  constructor
  intro g s u out ctx built placed lev st w d pre
  rw [code] at built
  obtain ⟨i, m, run, make⟩ := Build.bind_ok built
  have e := ctx.expr da run
  rw [sem]
  refine (arg.run ctx run (placed.before (forward i make)) lev st w d pre).bind ?_
  intro a q hq
  apply At.cases hq
  rintro d' ⟨w', state, keep, early, safe, z, read, val⟩
  obtain ⟨v, raw, produced⟩ := lower (ctx.advance e) ⟨early, safe, read⟩ val.raw
  refine eventually_weaken _ _ _ _ ?_ (produced make placed d' ⟨state.1, state.2.1⟩)
  rintro q ⟨pc, post⟩
  exact ⟨pc, Read.returned ctx pre e keep post raw⟩

end Preservation
end LeanGen.AArch64
