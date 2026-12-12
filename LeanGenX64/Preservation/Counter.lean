import LeanGenX64.Preservation.Bounded

/-! Control flow for the emitted counted loop, with an arbitrary body and arbitrary bound slots. -/

set_option autoImplicit false
namespace LeanGen.X64
namespace Preservation

open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)
open X64Cde (kernelOperations operand expressionAction statementAction resultAction)

variable {env : Dim.Env} {R S : Relation env} {g : World} {s u z : BuildState} {w : Words}
    {σ : Region} {t : Ty} {d : MachineData}

variable {lo hi : Slot} {low limit : UInt64} {body : Slot → Build Unit}
    {head done : String} {i : Nat} {st : σ.denoteIn env}

def withCounter (s : BuildState) := {s with size := s.size + 8}
def storeCounter (s : BuildState) (off : Nat) := push s (.store .double .lhs .stack off)
def loadCounter (s : BuildState) (off : Nat) := push s (.load .double .lhs .stack off)
def loopHead (s : BuildState) := freshPair (storeCounter (withCounter s) s.size)
def loopTest (s : BuildState) (head : String) := loadCounter (push (loopHead s) (.label head)) s.size
def loopWork (u : BuildState) (done : String) :=
  push u (.branchAtLeast done)
def loopInc (z : BuildState) (off : Nat) :=
  storeCounter (push (loadCounter z off) (.offset .lhs .lhs 1)) off
def loopExit (z : BuildState) (off : Nat) (head done : String) :=
  push (push (loopInc z off) (.jump head)) (.label done)

theorem counted_shape {final : BuildState}
    (built : (Build.counted lo hi body).run s = .ok ((),final)) :
    ∃ (a u z : BuildState) (head done : String),
      (Build.load .lhs lo).run s = .ok ((), a) ∧
      (Build.reserve 8).run a = .ok (a.size, withCounter a) ∧
      (Build.load .rhs hi).run (loopTest a head) = .ok ((),u) ∧
      (body (.stack a.size)).run (loopWork u done) = .ok ((),z) ∧
      final = loopExit z a.size head done := by
  unfold Build.counted at built
  obtain ⟨_, a, load, rest⟩ := Build.bind_ok built
  obtain ⟨off, b, reserve, rest'⟩ := Build.bind_ok rest
  obtain ⟨rfl,rfl⟩ := reserve_word reserve
  let head := s!".L_{a.name}_{a.nextLabel}"
  let done := s!".L_{a.name}_{a.nextLabel + 1}"
  let ending : Build Unit := do
    Build.load .lhs (.stack a.size)
    Build.emit (.offset .lhs .lhs 1)
    Build.emit (.store .double .lhs .stack a.size)
    Build.emit (.jump head)
    Build.emit (.label done)
  change (do
    Build.load .rhs hi
    Build.emit (.branchAtLeast done)
    body (.stack a.size)
    ending : Build Unit).run (loopTest a head) = _ at rest'
  obtain ⟨_, u, test, afterTest⟩ := Build.bind_ok rest'
  change (body (.stack a.size) >>= fun _ => ending).run (loopWork u done) = _ at afterTest
  obtain ⟨_, z, run, finish⟩ := Build.bind_ok afterTest
  exact ⟨a,u,z,head,done,load,reserve,test,run,(Prod.mk.inj (Except.ok.inj finish)).2.symm⟩

def Counter (g : World) {env : Dim.Env} (R : Relation env) (s : BuildState)
    (hi : Slot) (limit : UInt64) (i : Nat) {σ : Region} (st : σ.denoteIn env) (d : MachineData) : Prop :=
  ∃ w, State g R s σ st w d ∧ Operand g s w hi limit ∧ (w (s.size/8)).toNat = i

theorem State.zmms (pre : State g R s σ st w d) (zs : RegZmms) :
    State g R s σ st w {d with zmms := zs, df := false} :=
  ⟨⟨pre.1.1,pre.1.2.1,pre.1.2.2.1,pre.1.2.2.2.1,rfl⟩,pre.2⟩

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
    (room : a.size / 8 < g.c.capacity) (load : (Build.load .lhs lo).run s = .ok ((), a))
    (code : Loaded g.image g.origin (storeCounter (withCounter a) a.size))
    (pre : State g R a σ st w d) (start : Holds g.c w lo low) (bound : Operand g a w hi limit) :
    Eventually g.image.step (At g.image g.origin (loopHead a) (Counter g R a hi limit low.toNat st))
      (g.image.atPC (pos g.origin s) d) := by
  have align : a.size / 8 * 8 = a.size := by have := ctx.aligned; omega
  apply Reaches.run _ pre.1 pre.2.1
  apply load_exec load (show Loaded g.image g.origin a from code.init) pre.1.2.1 start
  refine Reaches.store (s := withCounter a) (i := a.size/8) code room ?_ ?_
  · change d.regs.rsp.toBitVec + _ = _
    rw [pre.1.2.1, wordAddr,align]
    rfl
  intro zs mem hm
  exact Eventually.done _ ⟨rfl, ((pre.zmms zs).writeAcc low).set_counter ctx room bound low rfl hm⟩

theorem compare_at {m : Image} {k j : Nat} {tail : Program}
    (hd : m.program.drop k = Frame.op (.cmp (.reg .rax) (.reg .r12)) ::
      Frame.op (.jcc .nc done) :: tail) (hj : m.program[j]? = some (.label done)) :
    Eventually (step1 m.program.toExecutable) (fun q => ∃ flags, q = m.atPC
      (if d.regs.r12.toNat ≤ d.regs.rax.toNat then j else k+2) {d with status := flags}) (m.atPC k d) := by
  apply step_at (Frame.head hd)
  apply step_at (Frame.head (Frame.next hd))
  letI := m.program.toExecutable.labels
  have lab := Kraken.Labels.label!_of_label? (Image.resolve hj)
  have carry : (flags d.regs.rax.toBitVec d.regs.r12.toBitVec).cf =
      decide (d.regs.rax.toNat < d.regs.r12.toNat) := flag_carry ..
  simp only [Directive.interp,Instr.interp,Operation.interp,
    Reg.rax,Reg.r12,get64_low,Reg64s.get64,CondCode.interp, lab]
  unfold flags at carry
  by_cases le : d.regs.r12.toNat ≤ d.regs.rax.toNat
  · simp only [carry, Nat.not_lt.mpr le,le,decide_false,Bool.not_false,↓reduceIte,Kraken.Effects.All]
    exact .done _ ⟨_,rfl⟩
  · simp only [carry, Nat.lt_of_not_ge le, le,decide_true,Bool.not_true,Bool.false_eq_true,
      ↓reduceIte,Kraken.Effects.All]
    exact .done _ ⟨_,rfl⟩

theorem counter_test {final : BuildState} (ctx : Scope g R s)
    (room : s.size / 8 < g.c.capacity)
    (test : (Build.load .rhs hi).run (loopTest s head) = .ok ((), u))
    (code : Loaded g.image g.origin (loopWork u done))
    (target : Loaded g.image g.origin (push final (.label done)))
    (pre : Counter g R s hi limit i st d) :
    Eventually g.image.step
      (At g.image g.origin (if limit.toNat ≤ i then push final (.label done) else loopWork u done)
        (Counter g R s hi limit i st))
      (g.image.atPC (pos g.origin (loopHead s)) d) := by
  obtain ⟨w, valid, bound, val⟩ := pre
  have align : s.size / 8 * 8 = s.size := by have := ctx.aligned; omega
  have load := code.init
  have begin := load.before (Forward.load _ _ test)
  let post := At g.image g.origin (if limit.toNat ≤ i then push final (.label done) else loopWork u done)
    (Counter g R s hi limit i st)
  apply Reaches.run _ valid.1 valid.2.1
  have idx : Holds g.c w (.stack s.size) (w (s.size / 8)) := by
    have read := Holds.slot (c := g.c) (w := w) room
    rwa [align] at read
  have pc := pc_label begin.init.label
  suffices Reaches g.image.program g.c.frame post (pos g.origin (push (loopHead s) (.label head)))
      d.regs d.status w by
    intro zs mem hm
    have result := this zs mem hm
    unfold Frame.Runs at *
    unfold Image.pc at pc
    rw [pc] at result
    exact result
  refine load_exec (s := push (loopHead s) (.label head)) (x := .lhs)
    (t := loopTest s head) rfl begin valid.1.2.1 idx ?_
  refine load_exec test load valid.1.2.1 bound.2.2 ?_
  intro zs mem hm
  obtain ⟨tail,hd⟩ := code.last
  let data : MachineData := ⟨{d.regs with rax := w (s.size / 8),r12 := limit}, zs,d.status,false,mem⟩
  have cmp := compare_at (d := data) (k := pos g.origin u) (tail := tail) hd target.label
  refine eventually_weaken _ _ _ _ ?_ cmp
  rintro q ⟨flags,rfl⟩
  refine ⟨?_,w,⟨⟨⟨_,hm⟩,valid.1.2.1,valid.1.2.2.1,valid.1.2.2.2.1,rfl⟩,hm,valid.2.2⟩,bound,val⟩
  change g.image.pc (if limit.toNat ≤ (w (s.size / 8)).toNat then _ else _) = _
  rw [val]
  split
  · rw [pc_label target.label]
  · unfold loopWork
    rw [pos_push]
    rfl

theorem increment {m : Image} {o : Origin} {r : Reg64s} {a : StatusFlags}
    {f : Storage} {post : MachineState → Prop}
    (code : Loaded m o (push s (.offset .lhs .lhs 1)))
    (cont : Reaches m.program f post (pos o (push s (.offset .lhs .lhs 1)))
      {r with rax := r.rax + 1} a w) :
    Reaches m.program f post (pos o s) r a w := by
  intro zs mem hm
  obtain ⟨tail,hd⟩ := code.last
  rw [pos_push] at cont
  change m.program.drop _ = Frame.op (.lea .rax ⟨some (.reg .rax), none, .int64 1⟩) :: tail at hd
  apply step_at (Frame.head hd)
  simp only [Directive.interp,Instr.interp,Operation.interp,AddrExpr.interp,ConstExpr.interp!,
    BitVec.signed,BitVec.toAddressSize,Width.bits,Kraken.Effects.All]
  simp [BitVec.ofInt_add,BitVec.take,BitVec.extractLsb']
  exact cont zs mem hm

theorem counter_next (ctx : Scope g R s) (room : s.size / 8 < g.c.capacity)
    (entry : Loaded g.image g.origin (push (loopHead s) (.label head)))
    (code : Loaded g.image g.origin (push (loopInc z s.size) (.jump head)))
    (lt : i < limit.toNat) (pre : Counter g R s hi limit i st d) :
    Eventually g.image.step (At g.image g.origin (loopHead s) (Counter g R s hi limit (i+1) st))
      (g.image.atPC (pos g.origin z) d) := by
  obtain ⟨w, valid, bound, val⟩ := pre
  have align : s.size / 8 * 8 = s.size := by have := ctx.aligned; omega
  let slot := s.size / 8
  have idx : Holds g.c w (.stack s.size) (w slot) := by
    have read := Holds.slot (c := g.c) (w := w) room
    rwa [align] at read
  apply g.image.flatten
  apply Reaches.run _ valid.1 valid.2.1
  apply load_exec (s := z) (x := .lhs) (t := loadCounter z s.size) rfl code.init.init.init valid.1.2.1 idx
  apply increment code.init.init
  refine Reaches.store (i := slot) code.init room ?_ ?_
  · change d.regs.rsp.toBitVec + _ = _
    rw [valid.1.2.1,wordAddr,align]
    rfl
  intro zs mem hm
  have eq : (w slot + 1).toNat = i+1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt]
    · rw [show (w slot).toNat = i from val]
    · rw [show (w slot).toNat = i from val]
      exact Nat.lt_of_le_of_lt lt limit.toNat_lt_size
  apply Eventually.done
  refine Eventually.step _ _ (jump code.last entry.label ?_) (fun _ h => .done _ h)
  exact ⟨rfl, ((valid.zmms zs).writeAcc _).set_counter ctx room bound _ eq hm⟩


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
  have start := check.init.before (Forward.load _ _ test)
  have pair : Extends (withCounter a) (loopHead a) :=
    (Extends.push ..).trans ⟨List.prefix_refl _, Nat.le_refl _, rfl, rfl, Or.inl rfl⟩
  have step : Extends (withCounter a) (loopWork u done) :=
    (((pair.trans (.push ..)).trans (.push ..)).trans (Forward.load _ _ test)).trans (.push ..)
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
end LeanGen.X64
