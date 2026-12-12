import LeanGenX64.Procedure
import LeanGenX64.LeafCorrectness
import LeanGen.Kraken.RuntimeCorrectness

/-! Specialize the derivation carried by every kernel to the direct interpreter
and the System V builder. Track every argument, including array dimensions. -/

set_option autoImplicit false
namespace LeanGen.X64
export Native (NativeType Slot Signature nativeType leafType arrayDimensions)
abbrev BuildState := Native.BuildState Step
namespace Build
export Native (Binary)
abbrev frameBytes := Frame.frameBytes
end Build
end LeanGen.X64

namespace LeanGen.X64Cde
open X64 (generator Slot Build)
abbrev Value := generator.Value
abbrev Statement := generator.Statement
abbrev dimension := generator.dimension
abbrev bounded := generator.bounded
abbrev element := generator.element
abbrev read := generator.readAt
abbrev flatten {σ : Cde.Region} {t : Cde.Ty} := generator.flatten (σ := σ) (t := t)
abbrev initializeCells := generator.initializeCells
abbrev writeValue := generator.writeValue
abbrev result := generator.result
abbrev applyCall {σ : Cde.Region} {r : Cde.Scalar} := generator.applyCall (σ := σ) (r := r)

private abbrev target := generator.target
private abbrev variables := generator.variables
private abbrev interpret : CdeTop.Link.Bind target := @Native.Generator.interpret generator
private abbrev bindFunction {ps : List CdeTop.Param} {r : Cde.Scalar} :=
  generator.bindFunction (ps := ps) (r := r)

/-- The operations beneath the named linker. A kernel's derivation can be
instantiated here without replaying the source or inspecting native output. -/
abbrev kernelOperations := target.toOperations

/-- The selected function behind a typed reference in a lowered procedure. -/
def callee {ps : List CdeTop.Param} {r : Cde.Scalar} (s : kernelOperations.Symbol ps r) :
    X64.Function := s.function

def operand {σ : Cde.Region} {t : Cde.Ty} (v : Slot) : kernelOperations.Exp σ t := ⟨pure v⟩

def expressionAction {σ : Cde.Region} {t : Cde.Ty} (v : kernelOperations.Exp σ t) : Build Slot := v.run

def statementAction {σ : Cde.Region} {t : Cde.Ty} (x : kernelOperations.Stm σ t) : Build (Option Slot) := x.run

def resultAction {σ : Cde.Region} {t : Cde.Ty} (x : kernelOperations.Stm σ t) : Build Slot := result x.run

def procedureAction {ps : List CdeTop.Param} {r : Cde.Scalar} (x : kernelOperations.Proc ps r) : Build Slot :=
  x.run


end LeanGen.X64Cde

namespace LeanGen.X64
open CdeTop (Param ProcArgs)
open CdeTop.Operations (Derives)
open X64Cde (kernelOperations operand expressionAction statementAction procedureAction resultAction)

namespace Build
theorem bind_ok {α β} {a : Build α} {b : α → Build β} {s t : BuildState} {y : β}
    (h : (a >>= b).run s = .ok (y, t)) :
    ∃ x mid, a.run s = .ok (x, mid) ∧ (b x).run mid = .ok (y, t) := by
  change (a.run s >>= fun pair => (b pair.1).run pair.2) = _ at h
  obtain ⟨⟨x, mid⟩, hx, hy⟩ := CdeTop.exists_of_bind_eq_ok h
  exact ⟨x, mid, hx, hy⟩

end Build

namespace Preservation
abbrev Relation (env : Cde.Dim.Env) :=
  CdeTop.Operations.Relation (Semantics.kernelOperations env) kernelOperations

def empty (env : Cde.Dim.Env) : Relation env where
  exp _ _ _ _ := False
  stm _ _ _ _ := False
  proc _ _ _ _ := False
  symbol _ _ _ _ := False

/-- Scalar values consume one argument word, buffers consume two. -/
inductive Actual where
  | scalar (k : Cde.Scalar) (x : k.denote)
  | array (k : Cde.Scalar) (xs : Array k.denote)

def actuals : (ps : List Param) → ProcArgs ps → List Actual
  | [], _ => []
  | .base k :: ps, xs =>
    let pair := ProcArgs.uncons (.base k) ps xs
    .scalar k pair.1 :: actuals ps pair.2
  | .array k :: ps, xs =>
    let pair := ProcArgs.uncons (.array k) ps xs
    .array k pair.1 :: actuals ps pair.2

/-- A trace of the real spills. Array dimensions count only array arguments. -/
inductive Formals (env : Cde.Dim.Env) :
    Relation env → BuildState → List Actual → Relation env → BuildState → Prop where
  | nil {R s} : Formals env R s [] R s
  | scalar {R S : Relation env} {s u t : BuildState} {k : Cde.Scalar} {x : k.denote} {v rest} :
    (Build.parameter (.scalar k)).run s = .ok (v, u) →
    Formals env (R.bind (σ := .closed) (t := .scalar k) (fun _ => .ok x) (operand v)) u rest S t →
    Formals env R s (.scalar k x :: rest) S t
  | array {R S : Relation env} {s u v t : BuildState} {k : Cde.Scalar} {xs : Array k.denote}
      {len ptr rest} (size : xs.size = env v.dimensions.size) :
    (Build.parameter .size).run s = .ok (len, u) →
    (Build.parameter .ptr).run u = .ok (ptr, v) →
    Formals env (R.bind (σ := .closed) (t := .array (.param v.dimensions.size) (.scalar k))
      (fun _ => .ok (xs.toVector.cast size)) (operand ptr))
      {v with dimensions := v.dimensions.push len} rest S t →
    Formals env R s (.array k xs :: rest) S t

def spill (s : BuildState) (ty : NativeType) (r : Word) : BuildState :=
  let code := if ty.bytes < 8 then s.code.push (.extend r (Build.subword ty.bytes) false) else s.code
  { s with
    params := s.params.push ty
    size := s.size + 8
    code := code.push (.store .double r .stack s.size)}

theorem parameter_ok {s t : BuildState} {ty : NativeType} {v : Slot}
    (ok : (Build.parameter ty).run s = .ok (v, t)) :
    ∃ r, argument s.params.size = .ok r ∧ s.size + 8 ≤ 32768 ∧
      v = .stack s.size ∧ t = spill s ty r := by
  cases h : argument s.params.size with
  | error msg =>
    simp [Build.parameter, h, ofExcept] at ok
    contradiction
  | ok r =>
    refine ⟨r, rfl, ?_⟩
    by_cases small : ty.bytes < 8
    · by_cases supported : (ty.bytes == 1 || ty.bytes == 2 || ty.bytes == 4) = true
      · simp [Build.parameter, h, ofExcept, Build.extend, small, supported, Build.save, Build.reserve,
          Build.emit, spill] at ok ⊢
        split at ok
        · contradiction
        · have result := Prod.mk.inj (Except.ok.inj ok)
          exact ⟨by omega, result.1.symm, result.2.symm⟩
      · simp [Build.parameter, h, ofExcept, Build.extend, small, supported] at ok
        contradiction
    · simp [Build.parameter, h, ofExcept, Build.extend, small, Build.save, Build.reserve,
        Build.emit, spill] at ok ⊢
      split at ok
      · contradiction
      · have result := Prod.mk.inj (Except.ok.inj ok)
        exact ⟨by omega, result.1.symm, result.2.symm⟩

theorem parameter_dims {s t : BuildState} {ty : NativeType} {v : Slot}
    (ok : (Build.parameter ty).run s = .ok (v, t)) : t.dimensions = s.dimensions := by
  obtain ⟨_, _, _, _, rfl⟩ := parameter_ok ok
  rfl

/-- After binding all parameters the two bodies are still related by an
operation-by-operation derivation. All free variables are formal operands. -/
structure Entry (env : Cde.Dim.Env) (r : Cde.Scalar) (R : Relation env)
    (s : BuildState) (args : List Actual) (value : Except Semantics.Fault r.denote)
    (ret : Slot) (final : BuildState) : Prop where
  opened : ∃ (S : Relation env) (t : BuildState)
    (a : (Semantics.kernelOperations env).Stm .closed (.scalar r))
    (b : kernelOperations.Stm .closed (.scalar r)),
    Formals env R s args S t ∧ Derives S (.stm .closed (.scalar r)) a b ∧
    value = Semantics.executeWith env a ∧ (resultAction b).run t = .ok (ret, final)

private theorem keep_size {i n : Nat} (ps : List Param) (xs : ProcArgs ps)
    (initial : Array Nat) (h : initial[i]? = some n) :
    (ProcArgs.sizes ps xs initial)[i]? = some n := by
  induction ps generalizing initial with
  | nil => exact h
  | cons p ps ih =>
    rw [ProcArgs.sizes, ProcArgs.foldl_cons]
    apply ih
    cases p with
    | base => exact h
    | array =>
      obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp h
      exact Array.getElem?_push_lt hi

private theorem specialize {env : Cde.Dim.Env} {r : Cde.Scalar}
    (ps : List Param) (xs : ProcArgs ps) (initial : Array Nat) {s : BuildState}
    (dims : s.dimensions.size = initial.size)
    (sizes : ∀ i, env i = (ProcArgs.sizes ps xs initial)[i]?.getD 0)
    {R : Relation env} {a : (Semantics.kernelOperations env).Proc ps r}
    {b : kernelOperations.Proc ps r}
    (h : Derives R (.proc ps r) a b) {ret : Slot} {final : BuildState}
    (built : (procedureAction b).run s = .ok (ret, final)) :
    Entry env r R s (actuals ps xs) (Semantics.applyBody ps (a s.dimensions.size) xs) ret final := by
  induction ps generalizing s initial R with
  | nil => cases h with | procBody statement => exact ⟨_, _, _, _, .nil, statement, rfl, built⟩
  | cons p ps ih =>
    let pair := ProcArgs.uncons p ps xs
    rw [Semantics.applyBody_cons]
    unfold ProcArgs.sizes at sizes
    rw [ProcArgs.foldl_cons] at sizes
    cases p with
    | base k =>
      cases h with | argBase hint next =>
        let x := pair.1
        obtain ⟨v, u, spill, rest⟩ := Build.bind_ok (a := Build.parameter (.scalar k)) built
        have eq := congrArg Array.size (parameter_dims spill)
        have tail := ih pair.2 initial (eq.trans dims) sizes
          (next (x := fun _ => .ok x) (y := operand v)) rest
        obtain ⟨S, t, a, b, steps, rel, src, code⟩ := tail.opened
        rw [← eq]
        exact ⟨S, t, a, b, .scalar spill steps, rel, src, code⟩
    | array k =>
      cases h with | argArray hint next =>
        let arr := pair.1
        obtain ⟨len, u, spill, rest⟩ := Build.bind_ok (a := Build.parameter .size) built
        obtain ⟨ptr, v, spill', rest'⟩ := Build.bind_ok (a := Build.parameter .ptr) rest
        have eq := congrArg Array.size ((parameter_dims spill').trans (parameter_dims spill))
        have lenEq : arr.size = env v.dimensions.size := by
          rw [sizes, eq, dims]
          change arr.size = (ProcArgs.sizes ps pair.2 (initial.push arr.size))[initial.size]?.getD 0
          rw [keep_size ps pair.2 (initial.push arr.size) (Array.getElem?_push_size ..)]
          rfl
        let w := {v with dimensions := v.dimensions.push len}
        have hw : w.dimensions.size = v.dimensions.size + 1 := by simp [w]
        have dimW : w.dimensions.size = (initial.push arr.size).size := by rw [hw, eq, dims, Array.size_push]
        have tail := ih pair.2 (initial.push arr.size) dimW sizes
          (next (.param v.dimensions.size) (x := fun _ => .ok (arr.toVector.cast lenEq))
            (y := operand ptr)) rest'
        obtain ⟨S, t, a, b, steps, rel, src, code⟩ := tail.opened
        rw [← eq, Semantics.kernel_argArray (length := lenEq), ← hw]
        exact ⟨S, t, a, b, .array lenEq spill spill' steps, rel, src, code⟩

abbrev dimensions (ps : List Param) (xs : ProcArgs ps) : Cde.Dim.Env :=
  fun i => (ProcArgs.sizes ps xs)[i]?.getD 0

/-- Instantiating every argument of a procedure produces a related body
whose input layout and dimension slots agree with the source call. -/
def Procedure {env : Cde.Dim.Env} (R : Relation env) {ps : List Param} {r : Cde.Scalar}
    (a : (Semantics.kernelOperations env).Proc ps r) (b : kernelOperations.Proc ps r) : Prop :=
  ∀ (xs : ProcArgs ps) (initial : Array Nat) {s : BuildState} {ret : Slot} {final : BuildState},
    s.dimensions.size = initial.size →
    (∀ i, env i = (ProcArgs.sizes ps xs initial)[i]?.getD 0) →
    (procedureAction b).run s = .ok (ret, final) →
    Entry env r R s (actuals ps xs) (Semantics.applyBody ps (a s.dimensions.size) xs) ret final

theorem procedure_entry {env : Cde.Dim.Env} {R : Relation env} {ps : List Param}
    {r : Cde.Scalar} {a b} (d : Derives R (.proc ps r) a b) : Procedure R a b := by
  intro xs initial s ret final dims sizes built
  exact specialize ps xs initial dims sizes d built


theorem kernel_entry {ps : List Param} {r : Cde.Scalar} {p : CdeTop.Kernel ps r}
    {name : String} {program : Program}
    (compiled : X64Cde.kernelProgram name p = .ok program)
    (regular : leaf? ⟨name, ps, r, (p X64Cde.top).describe {}⟩ = none) :
    ∃ ret mid final, (∀ xs : ProcArgs ps, let env := dimensions ps xs
      Entry env r (empty env) {name} (actuals ps xs) (Semantics.evalKernel p xs) ret mid) ∧
      (Build.load .arg0 ret).run mid = .ok ((), final) ∧ program = Frame.standalone name final := by
  obtain ⟨final,run,eq⟩ := Frame.kernel_body compiled regular
  obtain ⟨ret,mid,built,last⟩ := Build.bind_ok (a := (p generator.target).run) (b := Build.load .arg0) run
  refine ⟨ret, mid, final, ?_, last, eq⟩
  intro xs
  let env := dimensions ps xs
  have paired := p.construction (Semantics.kernelOperations env) kernelOperations (empty env)
  exact procedure_entry paired xs #[] rfl (fun _ => rfl) built

end Preservation
end LeanGen.X64
