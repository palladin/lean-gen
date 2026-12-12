import LeanGenX64.Preservation.Flow
import LeanGenX64.Preservation.Memory

/-! Composition at the boundary between the stateful instruction builder and
the linked list of Kraken directives. An instruction is fetched from the
whole image, even when it belongs to a nested block. -/

set_option autoImplicit false
namespace LeanGen.X64
namespace Preservation


/-- Kraken directive index and the global step index used to name division blocks. -/
structure Origin where
  pc : Nat
  index : Nat

variable {m : Image} {o : Origin} {s u t : BuildState} {d : Step} {α β : Type}

def push (s : BuildState) (d : Step) := { s with code := s.code.push d }

structure Extends (s t : BuildState) : Prop where
  code : s.code.toList <+: t.code.toList
  size : s.size ≤ t.size
  dims : t.dimensions = s.dimensions
  params : t.params = s.params
  space : t.size = s.size ∨ (t.size ≤ 32768 ∧ t.size % 8 = s.size % 8)

@[refl] theorem Extends.refl (s : BuildState) : Extends s s :=
  ⟨List.prefix_refl _, Nat.le_refl _, rfl, rfl, Or.inl rfl⟩

theorem Extends.trans (h : Extends s u) (g : Extends u t) : Extends s t :=
  ⟨h.code.trans g.code, Nat.le_trans h.size g.size, g.dims.trans h.dims, g.params.trans h.params,
    by have := h.space; have := g.space; omega⟩

theorem Extends.push (s : BuildState) (d : Step) : Extends s (Preservation.push s d) := by
  refine ⟨?_, Nat.le_refl _, rfl, rfl, Or.inl rfl⟩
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

theorem Forward.push (d : Step) : Forward (Build.emit d) := by
  intro s x t h
  have eq : Preservation.push s d = t := (Prod.mk.inj (Except.ok.inj h)).2
  rw [← eq]
  exact Extends.push ..

def Loaded (m : Image) (o : Origin) (s : BuildState) : Prop :=
  segment s.code.toList o.index <+: m.program.drop o.pc

abbrev pos (o : Origin) (s : BuildState) := o.pc + (segment s.code.toList o.index).length

theorem Loaded.before (h : Loaded m o t) (e : Extends s t) : Loaded m o s := by
  obtain ⟨suffix,eq⟩ := e.code
  unfold Loaded at h
  rw [← eq,segment_append] at h
  exact (List.prefix_append ..).trans h

theorem Loaded.last (h : Loaded m o (push s d)) :
    ∃ tail, m.program.drop (pos o s) = lowerStep (s.code.size+o.index) d ++ tail := by
  obtain ⟨tail, ht⟩ := h
  simp only [push, Array.toList_push, segment_append, Array.length_toList, List.append_assoc] at ht
  refine ⟨tail, ?_⟩
  rw [pos, ← List.drop_drop, ← ht, List.drop_left]
  simp [segment]

theorem Loaded.label {name : String} (h : Loaded m o (push s (.label name))) :
    m.program[pos o s]? = some (.label name) := by
  obtain ⟨tail, hd⟩ := h.last
  exact Frame.head (tail := tail) hd

theorem Loaded.init (h : Loaded m o (push s d)) : Loaded m o s :=
  h.before (Extends.push ..)

theorem pos_push (d : Step) :
    pos o (push s d) = pos o s + (lowerStep (s.code.size+o.index) d).length := by
  simp only [pos, push, Array.toList_push, segment_append, List.length_append, Array.length_toList]
  simp [segment, Nat.add_assoc]

/-- At a code boundary, both the program counter and the data invariant matter. -/
def At (m : Image) (o : Origin) (s : BuildState) (P : MachineData → Prop)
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
  rw [pos_push, show (lowerStep (s.code.size+o.index) (.label name)).length = 1 by rfl, Image.pc, m.program.toExecutable.addrOf_succ hc]
  simp [Kraken.Layout.size, hd, Image.pc]

/-- The semantics of a block placed between two states of the real builder. -/
def Simulates (m : Image) (o : Origin) (s t : BuildState)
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
end LeanGen.X64
