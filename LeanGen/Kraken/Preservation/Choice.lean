import LeanGen.Kraken.Preservation.Loop

/-! Conditional execution and failed bounds checks in Kraken. The two
arms are emitted consecutively, but only the selected arm must run. -/

set_option autoImplicit false
namespace LeanGen.AArch64
namespace Preservation


variable {s t : BuildState} {p : Slot} {yes no : Build Unit} {m : Image} {o : Nat}

theorem if_shape (h : (Build.ifThenElse p yes no).run s = .ok ((), t)) :
    ∃ (other done : String) (u v w : BuildState),
      (Build.load .X9 p).run (freshPair s) = .ok ((), u) ∧
      yes.run (push u (instr (.CBZ .X9 (.label other)))) = .ok ((), v) ∧
      no.run (push (push v (instr (.B (.label done)))) (.label other)) = .ok ((), w) ∧
      t = push w (.label done) := by
  let other := s!".L_{s.name}_{s.nextLabel}"
  let done := s!".L_{s.name}_{s.nextLabel + 1}"
  let right : Build Unit := do no; Build.push (.label done)
  let jump : Build Unit := do Build.emit (.B (.label done)); Build.push (.label other); right
  change (do
      Build.load .X9 p
      Build.emit (.CBZ .X9 (.label other))
      yes
      jump : Build Unit).run (freshPair s) = _ at h
  obtain ⟨_, u, ld, afterLoad⟩ := Build.bind_ok h
  change (yes >>= fun _ => jump).run (push u (instr (.CBZ .X9 (.label other)))) = _ at afterLoad
  obtain ⟨_, v, taken, rest⟩ := Build.bind_ok afterLoad
  change right.run (push (push v (instr (.B (.label done)))) (.label other)) = _ at rest
  obtain ⟨_, w, skipped, finish⟩ := Build.bind_ok rest
  exact ⟨other, done, u, v, w, ld, taken, skipped, (Prod.mk.inj (Except.ok.inj finish)).2.symm⟩

theorem Forward.ite (ld : Forward (Build.load .X9 p)) (y : Forward yes) (n : Forward no) :
    Forward (Build.ifThenElse p yes no) := by
  rintro s ⟨⟩ t h
  obtain ⟨other, done, u, v, w, load, a, b, rfl⟩ := if_shape h
  have pair : Extends s (freshPair s) := ⟨List.prefix_refl _, Nat.le_refl _, rfl, Or.inl rfl⟩
  have l := ((pair.trans (ld load)).trans (.push ..)).trans (y a)
  exact (((l.trans (.push ..)).trans (.push ..)).trans (n b)).trans (.push ..)

theorem Observes.after {α : Type} {v : Except Semantics.Fault α}
    {P Q : α → MachineState → Prop} {q : MachineState}
    (h : Observes m v P q) (next : ∀ x t, P x t → Eventually m.step (Q x) t) :
    Observes m v Q q := by
  cases v with
  | ok x => exact eventually_trans _ _ _ _ h (next x)
  | error f => cases f <;> exact h

theorem if_simulates {α : Type} {I : MachineData → Prop} {R : α → MachineData → Prop}
    {val : Bool} (res : Bool → Except Semantics.Fault α)
    (h : (Build.ifThenElse p yes no).run s = .ok ((), t)) (placed : Loaded m o t)
    (y : Forward yes) (n : Forward no) (loadFwd : Forward (Build.load .X9 p))
    (ld : ∀ {a z}, (Build.load .X9 p).run a = .ok ((), z) → Loaded m o z →
      Simulates m o a z (.ok ()) I (fun _ d => I d ∧ flag val d))
    (ok : ∀ {a z}, (if val then yes else no).run a = .ok ((), z) → Extends s a → Loaded m o z → z.size ≤ t.size →
      Simulates m o a z (res val) I R) :
    Simulates m o s t (res val) I R := by
  obtain ⟨other, done, u, v, w, load, a, b, rfl⟩ := if_shape h
  have noStart := placed.init.before (n b)
  have yesStart := noStart.init.init.before (y a)
  have pair : Extends s (freshPair s) := ⟨List.prefix_refl _, Nat.le_refl _, rfl, Or.inl rfl⟩
  have guardPos := pair.trans (loadFwd load)
  intro d hd
  refine Observes.before (P := At m o u (fun d => I d ∧ flag val d))
    (ld load yesStart.init d hd) ?_
  intro q hq
  apply At.cases hq
  rintro data ⟨inv, zero⟩
  let choose := fun t => t = m.atPC
    (if data.regs.X9 = 0 then pos o (push v (instr (.B (.label done)))) else pos o u + 1) data
  have path : Eventually m.step choose (m.atPC (pos o u) data) :=
    .step _ _ (cbz (P := choose) yesStart.last noStart.last rfl) (fun _ h => .done _ h)
  refine Observes.before path ?_
  rintro _ rfl
  cases val
  · rw [ite_eq_left (zero.mpr rfl)]
    refine ((ok b ((((guardPos.trans (.push ..)).trans (y a)).trans (.push ..)).trans (.push ..))
        placed.init (Nat.le_refl _)).post (q := m.atPC _ data)
      ⟨(pc_label noStart.last).symm, inv⟩).weaken ?_
    exact fun _ _ hq => ⟨hq.1.trans (pc_label placed.last).symm, hq.2⟩
  · rw [ite_eq_right (fun eq => Bool.noConfusion (zero.mp eq))]
    refine ((ok a (guardPos.trans (.push ..)) noStart.init.init (n b).size).post (q := m.atPC _ data)
      ⟨by rw [pos_push], inv⟩).after ?_
    intro x q hq
    apply At.cases hq
    intro data post
    exact .step _ _ (jump noStart.init.last placed.last ⟨(pc_label placed.last).symm, post⟩)
      (fun _ h => .done _ h)


def freshOne (s : BuildState) := {s with nextLabel := s.nextLabel + 1}

theorem check_shape (h : (Build.check p).run s = .ok ((), t)) :
    ∃ (ok : String) (u : BuildState), (Build.load .X9 p).run (freshOne s) = .ok ((), u) ∧
      t = push (push (push u (instr (.CBNZ .X9 (.label ok)))) (instr (.BL (.label "abort"))))
        (.label ok) := by
  let ok := s!".L_{s.name}_{s.nextLabel}"
  change (do
      Build.load .X9 p
      Build.emit (.CBNZ .X9 (.label ok))
      Build.emit (.BL (.label "abort"))
      Build.push (.label ok) : Build Unit).run (freshOne s) = _ at h
  obtain ⟨_, u, load, rest⟩ := Build.bind_ok h
  exact ⟨ok, u, load, (Prod.mk.inj (Except.ok.inj rest)).2.symm⟩

theorem Forward.check (ld : Forward (Build.load .X9 p)) : Forward (Build.check p) := by
  rintro s ⟨⟩ t h
  obtain ⟨ok, u, load, rfl⟩ := check_shape h
  have one : Extends s (freshOne s) := ⟨List.prefix_refl _, Nat.le_refl _, rfl, Or.inl rfl⟩
  exact (((one.trans (ld load)).trans (.push ..)).trans (.push ..)).trans (.push ..)

theorem check_simulates {I : MachineData → Prop} {val : Bool}
    (h : (Build.check p).run s = .ok ((), t)) (placed : Loaded m o t)
    (linked : "abort" ∈ Kraken.Program.labels m.program)
    (ld : ∀ {a z}, (Build.load .X9 p).run a = .ok ((), z) → Loaded m o z →
      Simulates m o a z (.ok ()) I (fun _ d => I d ∧ flag val d)) :
    Simulates m o s t (if val then .ok () else .error .outOfBounds) I (fun _ => I) := by
  obtain ⟨ok, u, load, rfl⟩ := check_shape h
  intro d hd
  refine Observes.before (P := At m o u (fun d => I d ∧ flag val d))
    (ld load placed.init.init.init d hd) ?_
  intro q hq
  apply At.cases hq
  rintro data ⟨inv, zero⟩
  cases val
  · have jumpTo := placed.init.last
    rw [pos_push] at jumpTo
    refine Eventually.step _ (Eventually m.step m.aborts)
      (cbnz placed.init.init.last placed.last ?_) (fun _ h => h)
    rw [ite_eq_left (zero.mpr rfl)]
    exact .step _ _ (abort jumpTo linked) (fun _ hit => .done _ hit)
  · refine Eventually.step _ _ (cbnz placed.init.init.last placed.last ?_) (fun _ h => .done _ h)
    rw [ite_eq_right (fun eq => Bool.noConfusion (zero.mp eq))]
    exact ⟨(pc_label placed.last).symm, inv⟩

end Preservation
end LeanGen.AArch64
