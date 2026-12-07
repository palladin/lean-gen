import LeanGen.LLVM.Eval

/-! An induction invariant for sequential SSA declarations produced by the kernel builder. -/

set_option autoImplicit false

namespace LeanGen.LLVM
open Lean.IR (FnBody IRType VarId Arg)
open Eval (Frame Registers Value)

/-- Values of the live SSA variables in declaration order. The remaining registers in an
actual frame are available for later instructions. -/
def RegistersMatch (values : Array Value) (regs : Registers) : Prop :=
  ∀ i (hi : i < values.size), regs[i]? = some (some values[i])

theorem RegistersMatch.push {values : Array Value} {regs : Registers}
    (h : RegistersMatch values regs) (room : values.size < regs.size) (v : Value) :
    RegistersMatch (values.push v) (regs.set values.size (some v) room) := by
  intro i hi
  rw [Array.size_push] at hi
  by_cases same : i = values.size
  · subst i
    simp
  · have old : i < values.size := by omega
    simp [Ne.symm same, Array.getElem_push_lt old, h i old]

theorem RegistersMatch.lookup {values : Array Value} {regs : Registers} (h : RegistersMatch values regs)
    {x : VarId} {v : Value} (found : values[x.idx]? = some v) : Eval.lookup regs (.var x) = .ok v := by
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp found
  simp [Eval.lookup, h x.idx hi]

/-- A prefix of the builder's instruction continuation and primitive table, paired with
the expected register values for a particular input. -/
structure WordPrefix where
  values : Array Value
  ops : Array Prim := #[]
  code : FnBody → FnBody := id

namespace WordPrefix

def start (x : UInt64) : WordPrefix := { values := #[.word x.toNat] }

def state (s : WordPrefix) (owner : Lean.Name) : BuildState :=
  { owner, nextVar := s.values.size, primitives := s.ops, instructions := s.code
    params := #[⟨⟨0⟩, false, .uint64⟩], paramTypes := #[.scalar .u64] }

/-- Execute the prefix in any enclosing function with the indicated primitive-table prefix
and sufficient register space. The statement following the prefix and its budget are arbitrary. -/
def Sound (s : WordPrefix) (owner : Lean.Name) (input : UInt64) : Prop :=
  ∃ steps, ∀ (w : SizeWidth) (p : Program) (f : Frame) (stack : Eval.Stack) (mem : Eval.Memory)
    (more : Array Prim) (k : FnBody), f.function.decl.name = owner →
    f.function.primitives = s.ops ++ more → s.values.size ≤ f.regs.size →
    f.regs[0]? = some (some (.word input.toNat)) →
    ∃ regs, regs.size = f.regs.size ∧ RegistersMatch s.values regs ∧ ∀ fuel,
      Eval.run w p (fuel + steps) { f with body := s.code k } stack mem =
        Eval.run w p fuel { f with body := k, regs } stack mem

theorem sound_start (owner : Lean.Name) (x : UInt64) : (start x).Sound owner x := by
  refine ⟨0, fun w p f stack mem more k name table size arg => ⟨f.regs, rfl, ?_, fun _ => rfl⟩⟩
  intro i hi
  change i < 1 at hi
  have : i = 0 := by omega
  subst i
  exact arg

def emit (s : WordPrefix) (ops : Array Prim) (ty : IRType) (e : Lean.IR.Expr) (v : Value) : WordPrefix :=
  { values := s.values.push v, ops := s.ops ++ ops, code := s.code ∘ .vdecl ⟨s.values.size⟩ ty e }

/-- Append one validated SSA declaration. Only its local effect must be checked, even when
the preceding declarations came from an arbitrarily large operand. -/
theorem sound_emit {s : WordPrefix} {owner : Lean.Name} {input : UInt64}
    (h : s.Sound owner input) (ops : Array Prim) (ty : IRType) (e : Lean.IR.Expr) (v : Value)
    (step : ∀ (w : SizeWidth) (p : Program) (f : Frame) (stack : Eval.Stack) (mem : Eval.Memory)
      (more : Array Prim) (k : FnBody) (fuel : Nat), f.function.decl.name = owner →
      f.function.primitives = (s.ops ++ ops) ++ more → RegistersMatch s.values f.regs →
      (room : s.values.size < f.regs.size) →
      Eval.run w p (fuel + 1) {f with body := .vdecl ⟨s.values.size⟩ ty e k} stack mem =
        Eval.run w p fuel { f with body := k, regs := f.regs.set s.values.size (some v) room } stack mem) :
    (s.emit ops ty e v).Sound owner input := by
  obtain ⟨steps, before⟩ := h
  refine ⟨steps + 1, ?_⟩
  intro w p f stack mem more k name table size arg
  change (s.values.push v).size ≤ f.regs.size at size
  rw [Array.size_push] at size
  have table' : f.function.primitives = s.ops ++ (ops ++ more) := by
    simpa [emit, Array.append_assoc] using table
  obtain ⟨regs, len, matchRegs, prefixRun⟩ := before w p f stack mem (ops ++ more)
    (.vdecl ⟨s.values.size⟩ ty e k) name table' (by omega) arg
  have room : s.values.size < regs.size := by omega
  refine ⟨regs.set s.values.size (some v) room, by simpa using len, matchRegs.push room v, ?_⟩
  intro fuel
  rw [show fuel + (steps + 1) = (fuel + 1) + steps by omega]
  exact (prefixRun (fuel + 1)).trans
    (step w p {f with regs} stack mem more k fuel name table matchRegs room)

def literal (s : WordPrefix) (v : UInt64) : WordPrefix :=
  s.emit #[] .uint64 (.lit (.num v.toNat)) (.word v.toNat)

theorem sound_literal {s : WordPrefix} {owner : Lean.Name} {input : UInt64}
    (h : s.Sound owner input) (v : UInt64) : (s.literal v).Sound owner input := by
  apply sound_emit h
  intro w p f stack mem more k fuel name table regs room
  exact Eval.run_literal (f := { f with body := .vdecl ⟨s.values.size⟩ .uint64 (.lit (.num v.toNat)) k })
    rfl (by exact decide_eq_true v.toNat_lt_size) room

def binary (s : WordPrefix) (owner : Lean.Name) (op : Binary) (a b : VarId) (v : UInt64) : WordPrefix :=
  s.emit #[.binary op (.scalar .u64)] .uint64
    (.fap (primName owner s.ops.size) #[.var a, .var b]) (.word v.toNat)

theorem sound_binary {s : WordPrefix} {owner : Lean.Name} {input : UInt64} (h : s.Sound owner input)
    (op : Binary) {a b : VarId} {x y : UInt64} (v : UInt64)
    (left : s.values[a.idx]? = some (.word x.toNat)) (right : s.values[b.idx]? = some (.word y.toNat))
    (effect : ∀ w mem, (Eval.primitive w (.binary op (.scalar .u64)) [.word x.toNat, .word y.toNat]).run mem =
      .ok (.word v.toNat, mem)) : (s.binary owner op a b v).Sound owner input := by
  apply sound_emit h
  intro w p f stack mem more k fuel name table regs room
  let instruction := FnBody.vdecl ⟨s.values.size⟩ .uint64 (.fap (primName owner s.ops.size) #[.var a, .var b]) k
  apply Eval.run_primitive
    (f := {f with body := instruction})
    (x := ⟨s.values.size⟩) (ty := .uint64) (args := #[.var a, .var b]) (k := k)
    (i := s.ops.size) (op := .binary op (.scalar .u64))
    (values := #[.word x.toNat, .word y.toNat])
  · simp [instruction, name]
  · rw [table, Array.getElem?_append_left (by simp)]
    simp
  · have ha := regs.lookup left
    have hb := regs.lookup right
    change [Arg.var a, .var b].toArray.mapM (Eval.lookup f.regs) = _
    simp [ha, hb, bind, Except.bind, pure, Except.pure]
    rfl
  · exact effect w mem

/-- Close a verified prefix with a return and execute the actual resulting declaration. -/
theorem execute_finish (s : WordPrefix) (owner : Lean.Name) (input : UInt64) (r : VarId) (v : Value)
    (sound : s.Sound owner input) (result : s.values[r.idx]? = some v) (nonempty : 0 < s.values.size)
    (w : SizeWidth) :
    let f := Build.finish owner (.scalar .u64) r (s.state owner)
    ∃ steps, ∀ spare, Eval.execute #[f] owner #[.word input.toNat] (spare + steps) #[] w = .ok (v, #[]) := by
  let f := Build.finish owner (.scalar .u64) r (s.state owner)
  let regs := (Array.replicate s.values.size (none : Option Value)).set! 0 (some (.word input.toNat))
  let frame : Frame := ⟨f, s.code (.ret (.var r)), regs, #[], 0⟩
  have name : f.decl.name = owner := rfl
  have found : #[f].find? (·.decl.name == owner) = some f := by simp [name]
  obtain ⟨cost, run⟩ := sound
  obtain ⟨out, _, values, prefixRun⟩ := run w #[f] frame [] #[] #[] (.ret (.var r)) rfl
    (by change s.ops = s.ops ++ #[]; simp)
    (by change _ ≤ regs.size; simp [regs])
    (by change regs[0]? = _; simp [regs, Array.setIfInBounds, nonempty])
  refine ⟨cost + 1, fun spare => ?_⟩
  rw [Eval.execute_unary_word found (by rfl) (by rfl) nonempty]
  rw [show spare + (cost + 1) = (spare + 1) + cost by omega]
  exact (prefixRun (spare + 1)).trans
    (Eval.run_return (f := {frame with regs := out}) #[] spare (values.lookup result))

end WordPrefix
end LeanGen.LLVM
