import LeanGen.Kraken.Preservation.Branch

/-! Composition at the boundary between the stateful instruction builder and
the linked list of Kraken directives. An instruction is fetched from the
whole image, even when it belongs to a nested block. -/

set_option autoImplicit false
namespace LeanGen.AArch64
namespace Preservation


variable {m : Image} {o : Nat} {s u t : BuildState} {d : Directive} {α β : Type}

def push (s : BuildState) (d : Directive) := { s with code := s.code.push d }

structure Extends (s t : BuildState) : Prop where
  code : s.code.toList <+: t.code.toList
  size : s.size ≤ t.size
  dims : t.dimensions = s.dimensions
  space : t.size = s.size ∨ (t.size ≤ 32768 ∧ t.size % 8 = s.size % 8)

@[refl] theorem Extends.refl (s : BuildState) : Extends s s :=
  ⟨List.prefix_refl _, Nat.le_refl _, rfl, Or.inl rfl⟩

theorem Extends.trans (h : Extends s u) (g : Extends u t) : Extends s t :=
  ⟨h.code.trans g.code, Nat.le_trans h.size g.size, g.dims.trans h.dims,
    by have := h.space; have := g.space; omega⟩

theorem Extends.push (s : BuildState) (d : Directive) : Extends s (Preservation.push s d) := by
  refine ⟨?_, Nat.le_refl _, rfl, Or.inl rfl⟩
  simp [Preservation.push]

def Forward (a : Build α) : Prop :=
  ∀ ⦃s x t⦄, a.run s = .ok (x, t) → Extends s t

theorem Forward.bind {a : Build α} {b : α → Build β}
    (h : Forward a) (g : ∀ x, Forward (b x)) : Forward (a >>= b) := by
  intro s y t run
  obtain ⟨x, _, r, l⟩ := Build.bind_ok run
  exact (h r).trans (g x l)

theorem Forward.pure (x : α) : Forward (pure x) := by
  intro s y t h
  obtain rfl := (Prod.mk.inj (Except.ok.inj h)).2
  exact .refl _

theorem Forward.push (d : Directive) : Forward (Build.push d) := by
  intro s x t h
  have eq : Preservation.push s d = t := (Prod.mk.inj (Except.ok.inj h)).2
  rw [← eq]
  exact Extends.push ..

def Loaded (m : Image) (o : Nat) (s : BuildState) : Prop :=
  s.code.toList <+: m.program.drop o

abbrev pos (o : Nat) (s : BuildState) := o + s.code.size

theorem Loaded.before (h : Loaded m o t) (e : Extends s t) : Loaded m o s :=
  e.code.trans h

theorem Loaded.last (h : Loaded m o (push s d)) : m.program[pos o s]? = some d := by
  obtain ⟨tail, ht⟩ := h
  rw [pos, ← List.getElem?_drop, ← ht]
  simp [push]

theorem Loaded.init (h : Loaded m o (push s d)) : Loaded m o s :=
  h.before (Extends.push ..)

@[simp] theorem pos_push (d : Directive) : pos o (push s d) = pos o s + 1 := by
  simp [pos, push, Nat.add_assoc]

/-- At a code boundary, both the program counter and the data invariant matter. -/
def At (m : Image) (o : Nat) (s : BuildState) (P : MachineData → Prop)
    (q : MachineState) : Prop := q.pc = m.pc (pos o s) ∧ P q.data

theorem At.intro {P : MachineData → Prop} {data : MachineData} (h : P data) :
    At m o s P (m.atPC (pos o s) data) := ⟨rfl, h⟩

theorem At.cases {P : MachineData → Prop} {q : MachineState} {goal : MachineState → Prop}
    (h : At m o s P q) (next : ∀ data, P data → goal (m.atPC (pos o s) data)) : goal q := by
  obtain ⟨data, pc⟩ := q
  obtain ⟨eq, h⟩ := h
  change pc = _ at eq
  subst pc
  exact next _ h

theorem pc_label {name : String} (hd : m.program[pos o s]? = some (.label name)) :
    m.pc (pos o (push s (.label name))) = m.pc (pos o s) := by
  have hc : m.program.toExecutable.program[pos o s]? =
      some {directive := .label name, size := m.layout.size (pos o s)} := by
    simp [Kraken.Layout.apply_getElem?, hd]
  rw [pos_push, Image.pc, m.program.toExecutable.addrOf_succ hc]
  simp [Kraken.Layout.size, hd, Image.pc]

/-- The semantics of a block placed between two states of the real builder. -/
def Simulates (m : Image) (o : Nat) (s t : BuildState)
    (src : Except Semantics.Fault α) (P : MachineData → Prop) (Q : α → MachineData → Prop) : Prop :=
  ∀ d, P d → Observes m src (fun x => At m o t (Q x)) (m.atPC (pos o s) d)

variable {src : Except Semantics.Fault α} {P : MachineData → Prop} {Q : α → MachineData → Prop}

theorem Simulates.bind {f : α → Except Semantics.Fault β} {R : β → MachineData → Prop}
    (first : Simulates m o s u src P Q)
    (next : ∀ x, Simulates m o u t (f x) (Q x) R) :
    Simulates m o s t (src >>= f) P R := by
  intro d hd
  exact (first _ hd).bind fun x _ h => h.cases (next x)

theorem Simulates.pure {v : α} (h : ∀ d, P d → Q v d) :
    Simulates m o s s (.ok v) P Q :=
  fun d hd => .pure (.intro (h d hd))

theorem Simulates.weaken {R : α → MachineData → Prop}
    (h : Simulates m o s t src P Q) (w : ∀ x d, Q x d → R x d) :
    Simulates m o s t src P R :=
  fun d hd => (h d hd).weaken (fun x q hq => ⟨hq.1, w x q.data hq.2⟩)

theorem Simulates.post {q : MachineState} (h : Simulates m o s t src P Q)
    (start : At m o s P q) : Observes m src (fun x => At m o t (Q x)) q :=
  start.cases h

end Preservation
end LeanGen.AArch64
