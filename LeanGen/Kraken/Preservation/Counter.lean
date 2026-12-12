import LeanGen.Kraken.Preservation.Bounded

/-! Control flow for the emitted counted loop, with an arbitrary body and arbitrary bound slots. -/

set_option autoImplicit false
namespace LeanGen.AArch64
namespace Preservation

open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)
open AArch64Cde (kernelOperations operand expressionAction statementAction resultAction)

variable {env : Dim.Env} {R S : Relation env} {g : World} {s u z : BuildState} {w : Words}
    {σ : Region} {t : Ty} {d : MachineData}

variable {lo hi : Slot} {low limit : UInt64} {body : Slot → Build Unit}
    {head done : String} {i : Nat} {st : σ.denoteIn env}

def withCounter (s : BuildState) := {s with size := s.size + 8}
def storeCounter (s : BuildState) (off : Nat) := push s (instr (.STR .X9 (mem .SP off)))
def loadCounter (s : BuildState) (off : Nat) := push s (instr (.LDR .X9 (.addr (mem .SP off))))
def loopHead (s : BuildState) := freshPair (storeCounter (withCounter s) s.size)
def loopTest (s : BuildState) (head : String) := loadCounter (push (loopHead s) (.label head)) s.size
def loopWork (u : BuildState) (done : String) :=
  push (push u (instr (.SUBS_s .XZR .X9 (shift .X10)))) (instr (.B_cond .CS (.label done)))
def loopInc (z : BuildState) (off : Nat) :=
  storeCounter (push (loadCounter z off) (instr (.ADD_e .X9 .X9 1))) off
def loopExit (z : BuildState) (off : Nat) (head done : String) :=
  push (push (loopInc z off) (instr (.B (.label head)))) (.label done)

theorem counted_shape {final : BuildState}
    (built : (Build.counted lo hi body).run s = .ok ((),final)) :
    ∃ (a u z : BuildState) (head done : String),
      (Build.load .X9 lo).run s = .ok ((), a) ∧
      (Build.reserve 8).run a = .ok (a.size, withCounter a) ∧
      (Build.load .X10 hi).run (loopTest a head) = .ok ((),u) ∧
      (body (.stack a.size)).run (loopWork u done) = .ok ((),z) ∧
      final = loopExit z a.size head done := by
  unfold Build.counted at built
  obtain ⟨_, a, load, rest⟩ := Build.bind_ok built
  obtain ⟨off, b, reserve, rest'⟩ := Build.bind_ok rest
  obtain ⟨rfl,rfl⟩ := reserve_word reserve
  let head := s!".L_{a.name}_{a.nextLabel}"
  let done := s!".L_{a.name}_{a.nextLabel + 1}"
  let ending : Build Unit := do
    Build.load .X9 (.stack a.size)
    Build.emit (.ADD_e .X9 .X9 1)
    Build.emit (.STR .X9 (mem .SP a.size))
    Build.emit (.B (.label head))
    Build.push (.label done)
  change (do
    Build.load .X10 hi
    Build.emit (.SUBS_s .XZR .X9 (shift .X10))
    Build.emit (.B_cond .CS (.label done))
    body (.stack a.size)
    ending : Build Unit).run (loopTest a head) = _ at rest'
  obtain ⟨_, u, test, afterTest⟩ := Build.bind_ok rest'
  change (body (.stack a.size) >>= fun _ => ending).run (loopWork u done) = _ at afterTest
  obtain ⟨_, z, run, finish⟩ := Build.bind_ok afterTest
  exact ⟨a,u,z,head,done,load,reserve,test,run,(Prod.mk.inj (Except.ok.inj finish)).2.symm⟩

def Counter (g : World) {env : Dim.Env} (R : Relation env) (s : BuildState)
    (hi : Slot) (limit : UInt64) (i : Nat) {σ : Region} (st : σ.denoteIn env) (d : MachineData) : Prop :=
  ∃ w, State g R s σ st w d ∧ Operand g s w hi limit ∧ (w (s.size/8)).toNat = i

theorem State.set_counter (pre : State g R s σ st w d) (ctx : Scope g R s)
    (room : s.size/8 < g.c.capacity) (bound : Operand g s w hi limit)
    (x : UInt64) (eq : x.toNat = i) {m : DataMem} (store : g.c.frame.holds (w.set (s.size/8) x) m) :
    Counter g R s hi limit i st {d with dmem := m} := by
  obtain ⟨ins, written⟩ := pre.set_word room x store
  have := g.c.space
  have kept : Kept s w (w.set (s.size/8) x) := by
    intro j h
    have := ctx.aligned
    exact ite_eq_right (by omega)
  exact ⟨_, pre.kept ctx kept ins written, bound.keep (.refl _) kept,
    by simp only [Words.set, ↓reduceIte, eq]⟩

theorem counter_enter {a : BuildState} (ctx : Scope g R a)
    (room : a.size / 8 < g.c.capacity) (load : (Build.load .X9 lo).run s = .ok ((), a))
    (code : Loaded g.image g.origin (storeCounter (withCounter a) a.size))
    (pre : State g R a σ st w d) (start : Holds g.c w lo low) (bound : Operand g a w hi limit) :
    Eventually g.image.step (At g.image g.origin (loopHead a) (Counter g R a hi limit low.toNat st))
      (g.image.atPC (pos g.origin s) d) := by
  have align : a.size / 8 * 8 = a.size := by have := ctx.aligned; omega
  apply g.image.lift
  apply load_exec (r := d.regs) (flags := d.status) load
    (show Loaded g.image g.origin a from code.init) pre.1.2.1 start _ d.dmem pre.2.1.1
  refine Reaches.str .X9 .SP _ (a.size/8) code.last (Reaches.aligned_sp ?_)
    (Nat.lt_trans room (Nat.lt_add_of_pos_right (by decide))) ?_ ?_
  · change d.regs.SP.toBitVec % _ = _
    rw [pre.1.2.1]
    exact g.c.alignment.2.2
  · change d.regs.SP.toBitVec + _ = _
    rw [pre.1.2.1, wordAddr, align]
    rfl
  intro mem hm
  apply Eventually.done
  refine ⟨?_, (pre.write9 low).set_counter ctx room bound low rfl hm⟩
  simp [loopHead, freshPair, storeCounter, withCounter, pos, push, Nat.add_assoc]


theorem counter_test {final : BuildState} (ctx : Scope g R s)
    (room : s.size / 8 < g.c.capacity)
    (test : (Build.load .X10 hi).run (loopTest s head) = .ok ((), u))
    (code : Loaded g.image g.origin (loopWork u done))
    (target : Loaded g.image g.origin (push final (.label done)))
    (pre : Counter g R s hi limit i st d) :
    Eventually g.image.step
      (At g.image g.origin (if limit.toNat ≤ i then push final (.label done) else loopWork u done)
        (Counter g R s hi limit i st))
      (g.image.atPC (pos g.origin (loopHead s)) d) := by
  obtain ⟨w, valid, bound, val⟩ := pre
  have align : s.size / 8 * 8 = s.size := by have := ctx.aligned; omega
  have load := code.init.init
  have begin := load.before (Forward.load _ _ test)
  let post := At g.image g.origin (if limit.toNat ≤ i then push final (.label done) else loopWork u done)
    (Counter g R s hi limit i st)
  suffices Reaches g.image.program g.c.frame post (pos g.origin (loopHead s))
      d.regs d.status w from g.image.lift (this _ valid.2.1.1)
  refine Reaches.label begin.init.last ?_
  have idx : Holds g.c w (.stack s.size) (w (s.size / 8)) := by
    have read := Holds.slot (c := g.c) (w := w) room
    rwa [align] at read
  rw [← pos_push (.label head)]
  refine load_exec (s := push (loopHead s) (.label head)) (x := .X9)
    (t := loopTest s head) rfl begin valid.1.2.1 idx ?_
  refine load_exec test load valid.1.2.1 bound.2.2 ?_
  refine Reaches.compare .X9 .X10 code.init.last ?_
  intro flags carry
  change flags.c = decide (limit.toNat ≤ (w (s.size / 8)).toNat) at carry
  rw [val] at carry
  rw [← pos_push (instr (.SUBS_s .XZR .X9 (shift .X10)))]
  refine Reaches.branch done _ code.last (Image.find_label target.last) ?_
  simp only [carry, decide_eq_true_eq]
  intro mem hm
  have live : g.c.storage w d := valid.2.1
  apply Eventually.done
  refine ⟨?_, w, ⟨⟨⟨w, hm, live.2⟩, valid.1.2⟩, ⟨hm, live.2⟩, valid.2.2⟩, bound, val⟩
  split
  · rw [pc_label target.last]
  · unfold loopWork
    simp only [pos_push]

theorem counter_next (ctx : Scope g R s) (room : s.size / 8 < g.c.capacity)
    (entry : Loaded g.image g.origin (push (loopHead s) (.label head)))
    (code : Loaded g.image g.origin (push (loopInc z s.size) (instr (.B (.label head)))))
    (lt : i < limit.toNat) (pre : Counter g R s hi limit i st d) :
    Eventually g.image.step (At g.image g.origin (loopHead s) (Counter g R s hi limit (i+1) st))
      (g.image.atPC (pos g.origin z) d) := by
  obtain ⟨w, valid, bound, val⟩ := pre
  have align : s.size / 8 * 8 = s.size := by have := ctx.aligned; omega
  let slot := s.size / 8
  have idx : Holds g.c w (.stack s.size) (w slot) := by
    have read := Holds.slot (c := g.c) (w := w) room
    rwa [align] at read
  apply g.image.lift
  apply load_exec (r := d.regs) (flags := d.status) (s := z) (x := .X9)
    (t := loadCounter z s.size) rfl code.init.init.init valid.1.2.1 idx _ d.dmem valid.2.1.1
  refine Reaches.add .X9 .X9 1 code.init.init.last ?_
  rw [← pos_push (instr (.ADD_e .X9 .X9 1))]
  refine Reaches.str .X9 .SP _ slot code.init.last (Reaches.aligned_sp ?_)
    (Nat.lt_trans room (Nat.lt_add_of_pos_right (by decide))) ?_ ?_
  · change d.regs.SP.toBitVec % _ = _
    rw [valid.1.2.1]
    exact g.c.alignment.2.2
  · change d.regs.SP.toBitVec + _ = _
    rw [valid.1.2.1, wordAddr, align]
    rfl
  rw [← pos_push (instr (.STR .X9 (mem .SP s.size)))]
  refine Reaches.jump head _ code.last (Image.find_label entry.last) ?_
  intro mem hm
  have eq : (w slot + 1).toNat = i+1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt]
    · rw [show (w slot).toNat = i from val]
    · rw [show (w slot).toNat = i from val]
      exact Nat.lt_of_le_of_lt lt limit.toNat_lt_size
  exact Eventually.done _ ⟨rfl, (valid.write9 _).set_counter ctx room bound _ eq hm⟩


def Iterations {env : Dim.Env} (R : Relation env) (g : World) (s : BuildState)
    (hi : Slot) (limit : UInt64) {σ : Region} (act : Slot → Build Unit)
    (f : Nat → σ.denoteIn env → Except Semantics.Fault (Unit × σ.denoteIn env)) : Prop :=
  ∀ {a z}, Extends (withCounter s) a → (act (.stack s.size)).run a = .ok ((),z) →
    Placed g z → ∀ i, i < limit.toNat → ∀ st,
    Simulates g.image g.origin a z (f i st) (Counter g R s hi limit i st)
      (fun r => Counter g R s hi limit i r.2)

theorem counted_simulates {final : BuildState}
    {f : Nat → σ.denoteIn env → Except Semantics.Fault (Unit × σ.denoteIn env)}
    (ctx : Scope g R s) (built : (Build.counted lo hi body).run s = .ok ((),final))
    (placed : Placed g final) (fw : ∀ i, Forward (body i))
    (run : ∀ {a}, Extends s a → Scope g R a → a.size/8 < g.c.capacity →
      Iterations R g a hi limit (σ := σ) body f)
    (pre : State g R s σ st w d) (lower : Holds g.c w lo low) (upper : Operand g s w hi limit) :
    Observes g.image (Semantics.loop f low.toNat (limit.toNat-low.toNat) st)
      (fun r => At g.image g.origin final (Invariant g R s.dimensions σ r.2))
      (g.image.atPC (pos g.origin s) d) := by
  obtain ⟨a,u,z,head,done,load,reserve,test,exec,rfl⟩ := counted_shape built
  have work := fw _ exec
  have pz : Placed g z := ⟨placed.1.init.init.init.init.init, placed.2⟩
  have check := pz.1.before work
  have start := check.init.init.before (Forward.load _ _ test)
  have pair : Extends (withCounter a) (loopHead a) :=
    (Extends.push ..).trans ⟨List.prefix_refl _, Nat.le_refl _, rfl, Or.inl rfl⟩
  have step : Extends (withCounter a) (loopWork u done) :=
    ((((pair.trans (.push ..)).trans (.push ..)).trans (Forward.load _ _ test)).trans (.push ..)).trans (.push ..)
  have e := Forward.load _ _ load
  have ca := ctx.advance e
  have room : a.size / 8 < g.c.capacity := by
    have := g.c.space
    have space : a.size + 8 ≤ g.c.final.size := Nat.le_trans (step.trans work).size pz.2
    omega
  have enter := counter_enter ca room load start.init.init (pre.change e.dims)
    lower (upper.keep e (.refl _ _))
  refine Observes.before enter ?_
  intro q hq
  let inv := fun (i : Nat) (x : σ.denoteIn env) =>
    At g.image g.origin (loopHead a) (Counter g R a hi limit i x)
  let exit := fun (_ : Nat) (x : σ.denoteIn env) =>
    At g.image g.origin (loopExit z a.size head done) (Invariant g R s.dimensions σ x)
  refine counted_correct f limit.toNat inv exit ?_ ?_ low.toNat st q hq
  · intro i x q le hit
    apply At.cases hit
    intro data h
    have stop := counter_test ca room test check placed.1 h
    rw [ite_eq_left le] at stop
    refine eventually_weaken _ _ _ _ ?_ stop
    rintro r ⟨pc, w', state, _⟩
    exact ⟨pc, (state.change e.dims.symm).invariant⟩
  · intro i x q lt hit
    apply At.cases hit
    intro data h
    have again := counter_test ca room test check placed.1 h
    rw [ite_eq_right (Nat.not_le.mpr lt)] at again
    refine Observes.before again ?_
    intro r hr
    refine ((run e ca room step exec pz i lt x).post hr).after ?_
    intro y p hp
    apply At.cases hp
    exact fun _ h => counter_next ca room start.init placed.1.init lt h


end Preservation
end LeanGen.AArch64
