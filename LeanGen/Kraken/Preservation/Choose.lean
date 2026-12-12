import LeanGen.Kraken.Preservation.Check

/-! Branching expressions and short-circuit evaluation. -/

set_option autoImplicit false
namespace LeanGen.AArch64
namespace Preservation

open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)
open AArch64Cde (kernelOperations operand expressionAction statementAction resultAction)

variable {env : Dim.Env} {R S : Relation env} {g : World} {s u z : BuildState} {w : Words}
    {σ : Region} {t : Ty} {d : MachineData}

variable {st : σ.denoteIn env} {w' : Words} {v : Slot} {raw : UInt64}
    {act : Build Slot} {res : Except Semantics.Fault (t.denoteIn env)}

theorem load_flag {p : Slot} {b : Bool} {a : BuildState} (held : Holds g.c w p (bit b))
    (built : (Build.load .X9 p).run s = .ok ((), u)) (placed : Loaded g.image g.origin u) :
    Simulates g.image g.origin s u (.ok ()) (State g R a σ st w)
      (fun _ d => State g R a σ st w d ∧ flag b d) := by
  intro d pre
  obtain ⟨memory, fp, lr⟩ := pre.2.1
  apply g.image.lift
  apply load_exec (r := d.regs) (flags := d.status) built placed pre.1.2.1 held _ d.dmem memory
  intro mem hm
  have active := pre.write9 (bit b)
  apply Eventually.done
  apply At.intro
  refine ⟨⟨⟨⟨w, hm, fp, lr⟩, active.1.2⟩, ⟨hm, fp, lr⟩, active.2.2⟩, ?_⟩
  change bit b = 0 ↔ b = false
  cases b <;> decide

def selectBranch (off : Nat) (act : Build Slot) : Build Unit := do
  Build.load .X9 (← act)
  Build.emit (.STR .X9 (mem .SP off))

theorem Forward.select {off : Nat} (h : Forward act) : Forward (selectBranch off act) :=
  h.bind fun _ => (Forward.load ..).bind fun _ => Forward.emit _

theorem State.set_word {i : Nat} (pre : State g R s σ st w d) (room : i < g.c.capacity)
    (value : UInt64) {m : DataMem} (store : g.c.frame.holds (w.set i value) m) :
    g.c.inside {d with dmem := m} ∧ g.c.storage (w.set i value) {d with dmem := m} := by
  have held : g.c.storage (w.set i value) {d with dmem := m} :=
    ⟨store, by simp [Words.set, Nat.ne_of_gt room, pre.2.1.2.1],
      by simp [Words.set, show g.c.capacity+1 ≠ i by omega, pre.2.1.2.2]⟩
  exact ⟨⟨⟨_, held⟩, pre.1.2⟩, held⟩

theorem select_exec [Cde.ByValue t] {a : BuildState} {final : BuildState}
    (ctx : Scope g R s) (branch : Evaluates g R s w st t act res)
    (run : (selectBranch s.size act).run a = .ok ((), z))
    (e : Extends s a) (placed : Placed g z) (room : s.size + 8 ≤ g.c.final.size)
    (lt : s.size < final.size) :
    Simulates g.image g.origin a z res (State g R s σ st w)
      (Read g R s final σ t st w (.stack s.size)) := by
  intro d pre
  unfold selectBranch at run
  obtain ⟨i, m, work, rest⟩ := Build.bind_ok run
  obtain ⟨_, n, load, store⟩ := Build.bind_ok rest
  obtain rfl : push n (instr (.STR .X9 (mem .SP s.size))) = z := (Prod.mk.inj (Except.ok.inj store)).2
  have pl := placed.before (Extends.push ..)
  refine (branch.run e (.refl _ _) (ctx.advance e) work (pl.before (Forward.load _ _ load))
      d (pre.change e.dims)).after ?_
  intro x q hit
  apply At.cases hit
  rintro data ⟨words, valid, keep, early, safe, bits, read, val⟩
  let slot := s.size/8
  have align : slot*8 = s.size := by unfold slot; have := ctx.aligned; omega
  have cap : slot < g.c.capacity := by have := g.c.space; omega
  have free : ¬g.mutableWord slot := by have := g.c.space; intro h; have := ctx.allocated h; omega
  apply g.image.lift
  apply load_exec (r := data.regs) (flags := data.status) load pl.1 valid.1.2.1 read _ data.dmem valid.2.1.1
  refine Reaches.str .X9 .SP _ slot placed.1.last (Reaches.aligned_sp ?_)
    (Nat.lt_trans cap (Nat.lt_add_of_pos_right (by decide))) ?_ ?_
  · change data.regs.SP.toBitVec % _ = _
    rw [valid.1.2.1]
    exact g.c.alignment.2.2
  · change data.regs.SP.toBitVec + _ = _
    rw [valid.1.2.1, wordAddr, align]
    rfl
  intro mem hm
  have live := (valid.write9 bits).set_word cap bits hm
  let new := words.set slot bits
  have kept : Kept s w new := by
    intro j hj
    have := g.c.space
    exact (ite_eq_right (show ¬j = slot by omega)).trans (keep j (hj.imp_left (fun h => Nat.lt_of_lt_of_le h e.size)))
  have loaded : Holds g.c new (.stack s.size) bits := by
    have h := Holds.slot (c := g.c) (w := new) cap
    rw [align, show new slot = bits from ite_eq_left rfl] at h
    exact h
  apply Eventually.done
  refine ⟨?_, new, pre.kept ctx kept live.1 live.2, kept, lt, free, bits, loaded, val.raw.contents⟩
  rw [pos_push]


theorem Evaluates.choose [Cde.ByValue t] {p : Slot} {b : Bool} {yes no : Build Slot}
    (flag : Operand g s w p (bit b))
    (y : Forward yes) (n : Forward no)
    (chosen : Evaluates g R s w st t (if b then yes else no) res) :
    Evaluates g R s w st t (Build.choose p yes no) res := by
  constructor
  intro a z out w0 e k ctx built placed
  change (do
      let off ← Build.reserve 8
      Build.ifThenElse p (selectBranch off yes) (selectBranch off no)
      return LeanGen.Native.Slot.stack off : Build Slot).run a = _ at built
  obtain ⟨off, m, reserve, rest⟩ := Build.bind_ok built
  obtain ⟨_, j, branches, endEq⟩ := Build.bind_ok rest
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj endEq)
  have f := (Forward.reserve _ reserve)
  have after := Forward.ite (Forward.load _ _) y.select n.select branches
  obtain ⟨rfl,rfl⟩ := reserve_word reserve
  have size : a.size + 8 ≤ j.size := after.size
  intro d pre
  refine if_simulates (s := {a with size := a.size + 8}) (I := State g R a σ st w0) (val := b)
    (fun _ => res) branches placed.1 y.select n.select
    (Forward.load ..) (fun run pl => load_flag (flag.keep e k).2.2 run pl) ?_ d pre
  intro u z run scope place sz
  rw [← apply_ite (selectBranch a.size)] at run
  exact select_exec ctx (chosen.later e k) run (f.trans scope)
    ⟨place, Nat.le_trans sz placed.2⟩ (Nat.le_trans size placed.2) (by omega)

theorem Evaluates.ite [Cde.ByValue t] {p : Slot} {b : Bool} {yes no : Build Slot}
    {left right : Except Semantics.Fault (t.denoteIn env)}
    (flag : Operand g s w p (bit b))
    (y : Forward yes) (n : Forward no)
    (l : Evaluates g R s w st t yes left) (r : Evaluates g R s w st t no right) :
    Evaluates g R s w st t (Build.choose p yes no) (if b then left else right) := by
  refine Evaluates.choose flag y n ?_
  cases b
  · exact r
  · exact l

theorem Evaluates.const (b : Bool) :
    Evaluates g R s w st .bool (Build.literal .flag (if b then 1 else 0)) (.ok b) := by
  constructor
  intro a z out w0 e k ctx built placed d pre
  obtain ⟨rfl, rfl, fit⟩ := literal_ok built
  apply Observes.pure
  apply At.intro
  refine pre.operand trivial trivial (.lit fit) ?_
  cases b <;> rfl

variable {a : (Semantics.kernelOperations env).Exp σ .bool} {b : kernelOperations.Exp σ .bool}

theorem Expression.cond [Cde.ByValue t]
    {x y : (Semantics.kernelOperations env).Exp σ t} {i j : kernelOperations.Exp σ t}
    (da : Derives R (.exp σ .bool) a b) (dx : Derives R (.exp σ t) x i) (dy : Derives R (.exp σ t) y j)
    (test : Expression R a b) (left : Expression R x i) (right : Expression R y j) :
    Expression R ((Semantics.kernelOperations env).cond a x y) (kernelOperations.cond b i j) := by
  refine Expression.of_eval (act := do Build.choose (← expressionAction b) (expressionAction i) (expressionAction j)) rfl ?_
  intro g s w st ctx lev
  change Evaluates _ _ _ _ _ _ _ (do if ← a st then x st else y st)
  refine (test.eval lev).bind (ctx.expr da) (fun _ => Forward.choose (ctx.expr dx) (ctx.expr dy)) ?_
  intro u w1 p bits c e k h val
  exact Evaluates.ite (h.flag val) (ctx.expr dx) (ctx.expr dy) (left.eval lev) (right.eval lev)



theorem Expression.and
    {x : (Semantics.kernelOperations env).Exp σ .bool} {i : kernelOperations.Exp σ .bool}
    (da : Derives R (.exp σ .bool) a b) (dx : Derives R (.exp σ .bool) x i)
    (test : Expression R a b) (right : Expression R x i) :
    Expression R ((Semantics.kernelOperations env).and a x) (kernelOperations.and b i) := by
  refine Expression.of_eval (act := do
    Build.choose (← expressionAction b) (expressionAction i) (Build.literal .flag 0)) rfl ?_
  intro g s w st ctx lev
  change Evaluates _ _ _ _ _ _ _ (do if ← a st then x st else return false)
  refine (test.eval lev).bind (ctx.expr da) (fun _ => Forward.choose (ctx.expr dx) (Forward.literal .flag 0)) ?_
  intro u w1 p bits c e k h val
  exact Evaluates.ite (h.flag val) (ctx.expr dx) (Forward.literal .flag 0)
    (right.eval lev) (Evaluates.const false)

theorem Expression.or
    {x : (Semantics.kernelOperations env).Exp σ .bool} {i : kernelOperations.Exp σ .bool}
    (da : Derives R (.exp σ .bool) a b) (dx : Derives R (.exp σ .bool) x i)
    (test : Expression R a b) (right : Expression R x i) :
    Expression R ((Semantics.kernelOperations env).or a x) (kernelOperations.or b i) := by
  refine Expression.of_eval (act := do
    Build.choose (← expressionAction b) (Build.literal .flag 1) (expressionAction i)) rfl ?_
  intro g s w st ctx lev
  change Evaluates _ _ _ _ _ _ _ (do if ← a st then return true else x st)
  refine (test.eval lev).bind (ctx.expr da) (fun _ => Forward.choose (Forward.literal .flag 1) (ctx.expr dx)) ?_
  intro u w1 p bits c e k h val
  exact Evaluates.ite (h.flag val) (Forward.literal .flag 1) (ctx.expr dx)
    (Evaluates.const true) (right.eval lev)

end Preservation
end LeanGen.AArch64
