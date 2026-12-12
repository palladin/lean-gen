import LeanGen.Kraken.Preservation.Segment

/-! Composition for the actual unbounded loop builder. The hypotheses
describe only the guard including its result load, and one body execution. -/

set_option autoImplicit false
namespace LeanGen.AArch64
namespace Preservation


def freshPair (s : BuildState) := {s with nextLabel := s.nextLabel + 1 + 1}
def testAndLoad (guard : Build Slot) : Build Unit := do Build.load .X9 (← guard)

variable {s t : BuildState} {guard : Build Slot} {body : Build Unit}

theorem loop_shape (h : (Build.loop guard body).run s = .ok ((), t)) :
    ∃ (head done : String) (u v : BuildState),
      (testAndLoad guard).run (push (freshPair s) (.label head)) = .ok ((), u) ∧
      body.run (push u (instr (.CBZ .X9 (.label done)))) = .ok ((), v) ∧
      t = push (push v (instr (.B (.label head)))) (.label done) := by
  let head := s!".L_{s.name}_{s.nextLabel}"
  let done := s!".L_{s.name}_{s.nextLabel + 1}"
  let begin := push (freshPair s) (.label head)
  let ending : Build Unit := do
    Build.emit (.B (.label head))
    Build.push (.label done)
  change (do
      Build.load .X9 (← guard)
      Build.emit (.CBZ .X9 (.label done))
      body
      ending : Build Unit).run begin = _ at h
  obtain ⟨slot, a, guardRun, afterGuard⟩ := Build.bind_ok (a := guard) (s := begin) h
  obtain ⟨_, u, load, afterLoad⟩ := Build.bind_ok (a := Build.load .X9 slot) afterGuard
  change (body >>= fun _ => ending).run (push u (instr (.CBZ .X9 (.label done)))) = _ at afterLoad
  obtain ⟨_, v, run, finish⟩ := Build.bind_ok (a := body)
    (s := push u (instr (.CBZ .X9 (.label done)))) afterLoad
  refine ⟨head, done, u, v, ?_, run, ?_⟩
  · rw [testAndLoad, StateT.run_bind, guardRun]
    exact load
  · exact (Prod.mk.inj (Except.ok.inj finish)).2.symm

theorem Forward.loop (g : Forward (testAndLoad guard)) (b : Forward body) :
    Forward (Build.loop guard body) := by
  rintro s ⟨⟩ t h
  obtain ⟨head, done, u, v, run, work, rfl⟩ := loop_shape h
  have p : Extends s (freshPair s) := ⟨List.prefix_refl _, Nat.le_refl _, rfl, Or.inl rfl⟩
  exact (((((p.trans (.push ..)).trans (g run)).trans (.push ..)).trans (b work)).trans
    (.push ..)).trans (.push ..)

def flag (b : Bool) (d : MachineData) : Prop := d.regs.X9 = 0 ↔ b = false

theorem loop_simulates {m : Image} {o : Nat} {σ : Type}
    {test : Semantics.Exp σ .bool} {work : Semantics.Stm σ .unit}
    {I : σ → MachineData → Prop}
    (h : (Build.loop guard body).run s = .ok ((), t)) (placed : Loaded m o t)
    (g : Forward (testAndLoad guard)) (b : Forward body)
    (testCase : ∀ {a z}, (testAndLoad guard).run a = .ok ((), z) → Extends s a → Loaded m o z → z.size ≤ t.size →
      ∀ x, Simulates m o a z (test x) (I x) (fun val d => I x d ∧ flag val d))
    (bodyCase : ∀ {a z}, body.run a = .ok ((), z) → Extends s a → Loaded m o z → z.size ≤ t.size →
      ∀ x, Simulates m o a z (work x) (I x) (fun y => I y.2))
    (x : σ) : Simulates m o s t (Semantics.whileLoop test work x) (I x) (fun y => I y.2) := by
  obtain ⟨head, done, u, v, run, exec, rfl⟩ := loop_shape h
  have lv := placed.init.init
  have bodyStart := lv.before (b exec)
  have lu := bodyStart.init
  have entry := lu.before (g run)
  let begin := push (freshPair s) (.label head)
  have pair : Extends s (freshPair s) := ⟨List.prefix_refl _, Nat.le_refl _, rfl, Or.inl rfl⟩
  have guardPos : Extends s begin := pair.trans (.push ..)
  have prior := guardPos.trans (g run)
  let next := push u (instr (.CBZ .X9 (.label done)))
  let last := push v (instr (.B (.label head)))
  let endPos := push last (.label done)
  intro d hd
  refine while_correct test work (fun x => At m o (freshPair s) (I x))
    (fun x => At m o next (I x)) (fun x => At m o v (I x)) (fun x => At m o endPos (I x))
    ?_ ?_ ?_ x _ ⟨rfl, hd⟩
  · intro y q hq
    have start : At m o begin (I y) q := ⟨by rw [hq.1, pc_label entry.last], hq.2⟩
    have result := (testCase run guardPos lu (b exec).size y).post start
    cases tval : test y with
    | error f =>
      rw [tval] at result
      cases f <;> exact result
    | ok val =>
      rw [tval] at result
      refine eventually_trans _ _ _ _ result ?_
      intro r hr
      apply At.cases hr
      rintro data ⟨inv, zero⟩
      refine .step _ _ (cbz bodyStart.last placed.last ?_) (fun _ hit => .done _ hit)
      cases val
      · rw [ite_eq_left (zero.mpr rfl)]
        exact ⟨(pc_label placed.last).symm, inv⟩
      · rw [ite_eq_right (fun eq => Bool.noConfusion (zero.mp eq))]
        exact ⟨by simp [next], inv⟩
  · exact fun y _ hy => (bodyCase exec (prior.trans (.push ..)) lv (Nat.le_refl _) y).post hy
  · intro y q hq
    apply At.cases hq
    exact fun _ hy => jump placed.init.last entry.last ⟨rfl, hy⟩

end Preservation
end LeanGen.AArch64
