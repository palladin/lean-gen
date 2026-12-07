import LeanGen.Cde.Uniform
import LeanGen.LLVM.StraightLine
import LeanGen.LLVM.KernelPreservation

/-! Instantiation of source-level uniformity with the actual word compiler and IR machine. -/

set_option autoImplicit false

namespace LeanGen.LLVM.Preservation
open Lean.IR (VarId)
open Eval (Value)

private def Extends (before after : Array Value) : Prop := ∃ extra, after = before ++ extra

private theorem Extends.refl (a : Array Value) : Extends a a := ⟨#[], by simp⟩

private theorem Extends.trans {a b c : Array Value} (ab : Extends a b) (bc : Extends b c) : Extends a c := by
  obtain ⟨u, rfl⟩ := ab
  obtain ⟨v, rfl⟩ := bc
  exact ⟨u ++ v, Array.append_assoc ..⟩

private theorem Extends.get {a b : Array Value} (h : Extends a b) {i : Nat} {v : Value}
    (old : a[i]? = some v) : b[i]? = some v := by
  obtain ⟨extra, rfl⟩ := h
  have hi := Array.getElem?_eq_some_iff.mp old
  rwa [Array.getElem?_append_left hi.1]

private theorem extends_push (a : Array Value) (v : Value) : Extends a (a.push v) :=
  ⟨#[v], Array.push_eq_append ..⟩

/-- Every successful build of an operand extends the prefix with SSA declarations that
compute its source value and preserve all earlier operands. -/
private def Models (owner : Lean.Name) (input : UInt64) (source : Except Semantics.Fault UInt64)
    (action : Build VarId) : Prop :=
  ∀ s : WordPrefix, s.Sound owner input → s.values[0]? = some (.word input.toNat) →
    ∃ (value : UInt64) (t : WordPrefix) (r : VarId),
      source = .ok value ∧ action.run (s.state owner) = .ok (r, t.state owner) ∧
      Extends s.values t.values ∧ t.values[r.idx]? = some (.word value.toNat) ∧ t.Sound owner input

private theorem models_input (owner : Lean.Name) (x : UInt64) :
    Models owner x (.ok x) (pure ⟨0⟩) := by
  intro s sound input
  exact ⟨x, s, ⟨0⟩, rfl, rfl, .refl _, input, sound⟩

private theorem models_literal (owner : Lean.Name) (input v : UInt64) :
    Models owner input (.ok v) (Build.literal (.scalar .u64) v.toNat) := by
  intro s sound _
  refine ⟨v, s.literal v, ⟨s.values.size⟩, rfl, ?_, extends_push _ _, Array.getElem?_push_size,
    WordPrefix.sound_literal sound v⟩
  simp only [WordPrefix.state, WordPrefix.literal, WordPrefix.emit, Array.size_push, Array.append_empty]
  rfl

private theorem models_binary {owner : Lean.Name} {input : UInt64}
    {a b : Except Semantics.Fault UInt64} {ma mb : Build VarId}
    (left : Models owner input a ma) (right : Models owner input b mb) (op : Binary)
    (eval : UInt64 → UInt64 → UInt64) (effect : ∀ (x y : UInt64) w mem,
      (Eval.primitive w (.binary op (.scalar .u64)) [.word x.toNat, .word y.toNat]).run mem =
        .ok (.word (eval x y).toNat, mem)) :
    Models owner input (do return eval (← a) (← b))
      (do Build.primitive (.binary op (.scalar .u64)) #[← ma, ← mb]) := by
  intro s sound arg
  obtain ⟨x, mid, l, ha, hma, hsm, atLeft, midSound⟩ := left s sound arg
  obtain ⟨y, last, r, hb, hmb, hml, atRight, lastSound⟩ := right mid midSound (hsm.get arg)
  let v := eval x y
  refine ⟨v, last.binary owner op l r v, ⟨last.values.size⟩, ?_, ?_,
    (hsm.trans hml).trans (extends_push _ _), Array.getElem?_push_size,
    WordPrefix.sound_binary lastSound op v (hml.get atLeft) atRight (effect x y)⟩
  · rw [ha, hb]; rfl
  · change (do let (l, s₁) ← ma.run (s.state owner); let (r, s₂) ← mb.run s₁
               (Build.primitive (.binary op (.scalar .u64)) #[l, r]).run s₂) = _
    rw [hma]
    simp only [bind, Except.bind, hmb]
    simp only [WordPrefix.state, WordPrefix.binary, WordPrefix.emit, Array.size_push, ← Array.push_eq_append]
    rfl'

private def parameterScope : CdeTop.Link.Scope := { level := 1 }

private theorem word_laws (owner : Lean.Name) (input : UInt64) :
    Cde.WordRingLaws Semantics.backend LLVMCde.backend
      (fun a b => Models owner input (a ()) (LLVMCde.lowerExpression b parameterScope)) where
  lit v := by
    change Models owner input (.ok v) (Build.literal (.scalar .u64) (Cde.Scalar.u64.toBits v))
    rw [Cde.Scalar.toBits_u64]
    exact models_literal owner input v
  add ha hb := models_binary ha hb .add (· + ·) (fun x y w mem => by rw [UInt64.toNat_add]; rfl')
  sub ha hb := models_binary ha hb .sub (· - ·) (fun x y w mem => by
    rw [UInt64.toNat_sub]
    have bound : y.toNat < 2 ^ 64 := y.toNat_lt_size
    rw [show 2 ^ 64 - y.toNat + x.toNat = x.toNat + 2 ^ 64 - y.toNat by omega]
    rfl')
  mul ha hb := models_binary ha hb .mul (· * ·) (fun x y w mem => by rw [UInt64.toNat_mul]; rfl')

private def sourceWord (e : Cde.WordExpression) (x : UInt64) :=
  e Semantics.backend (fun _ => .ok x) ()

private def wordAction (e : Cde.WordExpression) (x : VarId) :=
  LLVMCde.lowerExpression (e LLVMCde.backend (LLVMCde.boundVariable 0 x)) parameterScope

private theorem uniform_models (e : Cde.WordExpression) (h : Cde.UniformWordRing e)
    (owner : Lean.Name) (x : UInt64) : Models owner x (sourceWord e x) (wordAction e ⟨0⟩) :=
  h Semantics.backend LLVMCde.backend _ (word_laws owner x) _ _ (models_input owner x)

/-- Wrap a final word expression in a named procedure using the public scalar ABI. -/
def wordProcedure (e : Cde.WordExpression) (C : CdeTop) : C.Proc [.base .u64] .u64 :=
  C.argBase "x" fun x => C.procBody (C.ret (e C.toCde x))

theorem wordProcedure_uniform (e : Cde.WordExpression) (uniform : Cde.UniformWordRing e) :
    CdeTop.Uniform (wordProcedure e) := by
  intro A B R laws
  apply laws.argBase "x"
  intro a b h
  exact laws.procBody (laws.ret (uniform A.toCde B.toCde _ laws.operations.toLaws.wordRing a b h))

private theorem lower_word_procedure (e : Cde.WordExpression) (owner : Lean.Name) (input : UInt64)
    {s : BuildState} {r : VarId}
    (built : (wordAction e ⟨0⟩).run ((WordPrefix.start input).state owner) = .ok (r, s)) :
    (LLVMCde.lowerProcedure (wordProcedure e LLVMCde.top)).run { owner } = .ok (r, s) := by
  with_unfolding_all
    change ((do
      let .var x ← (do let v ← wordAction e ⟨0⟩; return Lean.IR.Arg.var v) | throw "Missing scalar result"
      return x : Build VarId).run ((WordPrefix.start input).state owner)) = _
    simp [StateT.run, StateT.bind, bind, pure, Except.bind, Except.pure, StateT.pure] at built ⊢
    rw [built]
    rfl

/-- For every uniform word ring expression, compilation and execution agree for every
input, all sufficient fuel budgets, and both pointer widths. -/
theorem uniform_word_ring_agrees (e : Cde.WordExpression) (uniform : Cde.UniformWordRing e)
    (name : String) (p : Program) (compiled : LLVMCde.compileModule
      (LLVMCde.top.define name (wordProcedure e LLVMCde.top)) = .ok p) (x : UInt64) (w : SizeWidth) :
    ∃ (y : UInt64) (steps : Nat),
      Semantics.execute (Semantics.backend.ret (e Semantics.backend (fun _ => .ok x))) = .ok y ∧
      ∀ spare, Eval.execute p (.mkSimple name) #[.word x.toNat] (spare + steps) #[] w = .ok (.word y.toNat, #[]) := by
  let owner := Lean.Name.mkSimple name
  obtain ⟨value, out, r, source, built, extendsStart, output, sound⟩ :=
    uniform_models e uniform owner x (.start x) (WordPrefix.sound_start owner x) rfl
  have generated := lower_word_procedure e owner x built
  obtain ⟨f, hf, rfl⟩ := LLVMCde.function_of_compileModule_define compiled
  unfold Build.function at hf
  change (do let (v, s) ← (LLVMCde.lowerProcedure (wordProcedure e LLVMCde.top)).run {owner}
             return Build.finish owner (.scalar .u64) v s) = .ok f at hf
  rw [generated] at hf
  cases hf
  have first := extendsStart.get (i := 0) (v := .word x.toNat) (by rfl)
  obtain ⟨steps, runs⟩ := out.execute_finish owner x r _ sound output (Array.getElem?_eq_some_iff.mp first).1 w
  refine ⟨value, steps, ?_, runs⟩
  change Except.map Prod.fst (do let v ← sourceWord e x; return (v, ())) = .ok value
  rw [source]
  rfl

/-- Turn any tagless-final word ring expression into a checked procedure. -/
def wordKernel (e : Cde.WordExpression) (generated : Cde.UniformWordRing e) : CdeTop.Kernel [.base .u64] .u64 :=
  .of (fun C => C.argBase "x" fun x => C.procBody (C.ret (e C.toCde x))) (by
    intro A B R
    apply CdeTop.Operations.Derives.argBase "x"
    intro a b
    apply CdeTop.Operations.Derives.procBody
    apply CdeTop.Operations.Derives.ret
    exact generated A.toCde B.toCde (CdeTop.Operations.Derives (R.bind a b) (.exp .closed .u64))
      ⟨fun v => .lit (k := .u64) v, fun a b => .add a b, fun a b => .sub a b, fun a b => .mul a b⟩ a b
      (.bound CdeTop.Operations.Binding.here))

/-- The procedure theorem holds for every expression generated from its input, UInt64
literals, addition, subtraction and multiplication. -/
theorem wordKernel_correct (e : Cde.WordExpression) (generated : Cde.UniformWordRing e) :
    KernelCorrect (wordKernel e generated) :=
  kernel_correct (wordKernel e generated)

end LeanGen.LLVM.Preservation
