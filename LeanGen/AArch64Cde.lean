import LeanGen.Kraken.Leaf
import LeanGen.Kraken.Operations
import LeanGen.Kraken.Selection

/-! The AArch64 interpretation builds typed Kraken directives directly. -/

set_option autoImplicit false

namespace LeanGen.AArch64

def condition : Native.Comparison → CondCode
  | .eq => .EQ | .below => .CC | .above => .HI
  | .atMost => .LS | .lt => .LT | .gt => .GT

abbrev generator : Native.Generator where
  D := Directive
  literal := Build.literal
  parameter := Build.parameter
  alloc := Build.alloc
  convert := Build.convert
  fp := Build.fp
  bin := Build.bin
  cmp t c := Build.cmp t (condition c)
  offset := Build.offset
  read := Build.read
  store := Build.store
  check := Build.check
  choose := Build.choose
  ifThenElse := Build.ifThenElse
  counted := Build.counted
  loop := Build.loop
  call := Build.call
  function := Build.function
  leaf? := leaf?
  verify := @Module.verify

end LeanGen.AArch64

namespace LeanGen.AArch64Cde
open AArch64 (Build Slot generator)

abbrev backend := generator.backend
abbrev top := generator.top
abbrev Exp := backend.Exp
abbrev Stm := backend.Stm
abbrev Proc (ps : List CdeTop.Param) (r : Cde.Scalar) (writable : Option Cde.Scalar := none) :=
  generator.Proc ps r writable
abbrev ArrayArg := generator.ArrayArg
abbrev IndexedArraysKernel := generator.IndexedArraysKernel
export Native.Generator (MatrixShape MatrixKernel)

abbrev compileArray := generator.compileArray
abbrev compileIndexedArray (element result : Cde.Scalar) {count : Nat} :=
  generator.compileIndexedArray element result (count := count)
abbrev compileMatrix := generator.compileMatrix
abbrev compileArrays := generator.compileArrays
abbrev compileIndexedArrays {α β : Cde.Ty} [Cde.IsBase α] [Cde.IsBase β]
    {result : Cde.Scalar} {count : Nat} :=
  generator.compileIndexedArrays (α := α) (β := β) (result := result) (count := count)
abbrev compilePair {α : Cde.Ty} [Cde.IsBase α] := generator.compilePair (α := α)
abbrev compileKernel {ps : List CdeTop.Param} {r : Cde.Scalar} (name : String)
    (p : CdeTop.Kernel ps r) : Except String AArch64.Module :=
  generator.compileKernel name p
abbrev compileModule {α : Type} (m : top.Module α) [CdeTop.CheckExport top α] :
    Except String AArch64.Module := generator.compileModule m
abbrev compileProc {ps : List CdeTop.Param} {r : Cde.Scalar} {w : Option Cde.Scalar}
    (name : String) (p : Proc ps r w) : Except String AArch64.Function :=
  generator.compileProc name p
abbrev compileMutArray {k r : Cde.Scalar} (name : String) (p : CdeTop.MutArrayKernel k r) :
    Except String AArch64.Function := generator.compileMutArray name p

abbrev moduleEntry {ps : List CdeTop.Param} {r : Cde.Scalar} :=
  generator.moduleEntry (ps := ps) (r := r)

private theorem selector : generator.leaf? = AArch64.leaf? := rfl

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

theorem compileModule_check {α : Type} {m : top.Module α} [CdeTop.CheckExport top α]
    {fs : AArch64.Module} (compiled : compileModule m = .ok fs) :
    fs.check = .ok () := by
  obtain ⟨_, _, out⟩ := CdeTop.exists_of_bind_eq_ok compiled
  exact (AArch64.Module.verify_ok.mp out).2

/-- Every successfully compiled module admits a Kraken layout, both alone
and with the runtime entries used for concrete execution. -/
theorem compileModule_layout {α : Type} {m : top.Module α} [CdeTop.CheckExport top α]
    {fs : AArch64.Module} (compiled : compileModule m = .ok fs) :
    AArch64.CodeLayout.Checked fs.program :=
  AArch64.Module.checked_layout (compileModule_check compiled)

theorem compileKernel_layout {ps : List CdeTop.Param} {r : Cde.Scalar} {name : String}
    {p : CdeTop.Kernel ps r} {fs : AArch64.Module} (compiled : compileKernel name p = .ok fs) :
    AArch64.CodeLayout.Checked fs.program :=
  compileModule_layout compiled

private theorem symbol_of_compileModule_define {ps : List CdeTop.Param} {r : Cde.Scalar}
    {name : String} {proc : Proc ps r} {program : AArch64.Module}
    (compiled : compileModule (top.define name proc) = .ok program) :
    ∃ sym, top.bindProc #[] name proc = .ok sym ∧ program = #[sym.value.function] := by
  unfold compileModule Native.Generator.compileModule at compiled
  obtain ⟨⟨ref, entries⟩, linked, result⟩ := CdeTop.exists_of_bind_eq_ok compiled
  unfold CdeTop.Module.link at linked
  obtain ⟨⟨_, _⟩, built, checked⟩ := CdeTop.exists_of_bind_eq_ok linked
  rw [CdeTop.linkWith_define] at built
  obtain ⟨sym, bound, exports⟩ := CdeTop.exists_of_bind_eq_ok built
  cases exports
  obtain ⟨_, _, out⟩ := CdeTop.exists_of_bind_eq_ok checked
  cases out
  have eq := (AArch64.Module.verify_ok.mp result).1
  exact ⟨sym, bound, by rw [← eq]; simp⟩

/-- Successful code generation checks the standalone name and lexical body. -/
theorem validate_of_compileKernel {ps : List CdeTop.Param} {r : Cde.Scalar} {name : String}
    {p : CdeTop.Kernel ps r} {program : AArch64.Module} (compiled : compileKernel name p = .ok program) :
    CdeTop.Link.validate (fun _ => false) name ps r (p top).describe = .ok () := by
  obtain ⟨sym, bound, _⟩ := symbol_of_compileModule_define compiled
  simpa only [CdeTop.Link.contains_empty] using CdeTop.Link.validate_of_bind (C := target)
    (interpret := @interpret)
    (scope := #[]) (symbol := sym) bound

/-- A validated source definition selected for single-register code always links.
The actual compiler returns exactly that function as its entire module. -/
theorem compileKernel_of_leaf {ps : List CdeTop.Param} {r : Cde.Scalar} {name : String}
    {p : CdeTop.Kernel ps r} {f : AArch64.Function}
    (valid : CdeTop.Link.validate (fun _ => false) name ps r (p top).describe = .ok ())
    (selected : AArch64.leaf? ⟨name, ps, r, (p top).describe {}⟩ = some f) :
    compileKernel name p = .ok #[f] := by
  apply generator.compileKernel_of_leaf (p := p) valid selected
  exact AArch64.Module.verify_ok.mpr ⟨rfl, AArch64.Leaf.check_of_selected selected⟩

/-- The operations beneath the named linker. A kernel's derivation can be
instantiated here without replaying the source or inspecting native output. -/
abbrev kernelOperations := target.toOperations

/-- The selected function behind a typed reference in a lowered procedure. -/
def callee {ps : List CdeTop.Param} {r : Cde.Scalar} (s : kernelOperations.Symbol ps r) :
    AArch64.Function := s.function

def operand {σ : Cde.Region} {t : Cde.Ty} (v : Slot) : kernelOperations.Exp σ t := ⟨pure v⟩

def expressionAction {σ : Cde.Region} {t : Cde.Ty} (v : kernelOperations.Exp σ t) : Build Slot := v.run

def statementAction {σ : Cde.Region} {t : Cde.Ty} (x : kernelOperations.Stm σ t) : Build (Option Slot) := x.run

def resultAction {σ : Cde.Region} {t : Cde.Ty} (x : kernelOperations.Stm σ t) : Build Slot := result x.run

def procedureAction {ps : List CdeTop.Param} {r : Cde.Scalar} (x : kernelOperations.Proc ps r) : Build Slot :=
  x.run

/-- Expose the exact ordered entries used by the module compiler. -/
theorem entries_of_compileModule {α : Type} (m : top.Module α) [CdeTop.CheckExport top α]
    {fs : AArch64.Module} (compiled : compileModule m = .ok fs) :
    ∃ value entries, m.linkWith @top.bindProc = .ok (value,entries) ∧
      fs = entries.map (fun e => callee e.symbol.value) := by
  obtain ⟨⟨value,entries⟩,linked,out⟩ := CdeTop.exists_of_bind_eq_ok compiled
  unfold CdeTop.Module.link at linked
  obtain ⟨⟨v,all⟩,built,result⟩ := CdeTop.exists_of_bind_eq_ok linked
  obtain ⟨_,_,eq⟩ := CdeTop.exists_of_bind_eq_ok result
  cases eq
  exact ⟨_, _, built, (AArch64.Module.verify_ok.mp out).1.symm⟩

/-- The selected function comes from the same validated open body, either
by the unary selector or by running the general instruction builder. -/
theorem bound_open {scope : List CdeTop.Prototype} {ps : List CdeTop.Param} {r : Cde.Scalar}
    (p : CdeTop.OpenKernel scope ps r) (previous : CdeTop.Symbols top.Symbol scope)
    {name : String} {sym : top.Symbol ps r}
    (bound : top.bindProc (CdeTop.Symbols.entries scope previous) name (p.build top previous) = .ok sym) :
    let describe := (p.build top previous).describe
    CdeTop.Link.validate (CdeTop.Link.contains (CdeTop.Symbols.entries scope previous))
      name ps r describe = .ok () ∧
    sym.definition = ⟨name,ps,r,describe {}⟩ ∧
    (callee sym.value).name = name ∧
    (AArch64.leaf? ⟨name,ps,r,describe {}⟩ = some (callee sym.value) ∨
      Build.function name (.scalar r)
        (procedureAction (p.build kernelOperations (fun {_} i => (previous i).value))) =
          .ok (callee sym.value)) := by
  let defs := CdeTop.Symbols.entries scope previous
  let proc := p.build top previous
  refine ⟨CdeTop.Link.validate_of_bind (C := target) (interpret := @interpret) bound,
    CdeTop.Link.definition_of_bind (C := target) (interpret := @interpret) bound, ?_⟩
  have impl := CdeTop.Link.bind_value_of_ok (C := target) (interpret := @interpret)
    (scope := defs) (name := name) (proc := proc) (symbol := sym) bound
  unfold interpret Native.Generator.interpret at impl
  cases h : AArch64.leaf? ⟨name,ps,r,proc.describe {}⟩ with
  | some f =>
    rw [selector, h] at impl
    have eq : f = callee sym.value := congrArg Native.Generator.Symbol.function (Except.ok.inj impl)
    refine ⟨?_, .inl (congrArg some eq)⟩
    rw [← eq]
    exact (AArch64.Leaf.selected_code h).2.2.1
  | none =>
    rw [selector, h] at impl
    have project := CdeTop.Link.lower_open (C := target) (vars := variables)
      (link := @interpret) p @previous {}
    change bindFunction name (proc.lower {}) = .ok sym.value at impl
    unfold proc at impl
    rw [project] at impl
    obtain ⟨f,built,same⟩ := CdeTop.exists_of_bind_eq_ok impl
    have eq : f = callee sym.value := congrArg Native.Generator.Symbol.function (Except.ok.inj same)
    refine ⟨?_,.inr (built.trans (congrArg Except.ok eq))⟩
    rw [show generator.function = Build.function from rfl] at built
    unfold Build.function at built
    obtain ⟨⟨_,_⟩,_,result⟩ := CdeTop.exists_of_bind_eq_ok built
    rw [← eq, ← (AArch64.CodeLayout.verify_ok.mp result).1]
    rfl

/-- When the single-register selector declines a body, the linker returns
exactly the program built by interpreting its final operations. -/
theorem function_of_compileKernel {ps : List CdeTop.Param} {r : Cde.Scalar} {name : String}
    {p : CdeTop.Kernel ps r} {program : AArch64.Module}
    (compiled : compileKernel name p = .ok program)
    (regular : AArch64.leaf? ⟨name, ps, r, (p top).describe {}⟩ = none) :
    ∃ f, Build.function name (.scalar r) (procedureAction (p.build kernelOperations)) = .ok f ∧
      program = #[f] := by
  obtain ⟨sym, bound, rfl⟩ := symbol_of_compileModule_define compiled
  have h := CdeTop.Link.bind_value_of_ok (C := target) (interpret := @interpret)
    (scope := #[]) (name := name) (proc := p top) (symbol := sym) bound
  unfold interpret Native.Generator.interpret at h
  rw [selector, regular, CdeTop.Link.lower_kernel p target variables @interpret {}] at h
  change bindFunction name (p target) = .ok sym.value at h
  unfold bindFunction Native.Generator.bindFunction at h
  obtain ⟨f, built, eq⟩ := CdeTop.exists_of_bind_eq_ok h
  have value : f = sym.value.function := congrArg Native.Generator.Symbol.function (Except.ok.inj eq)
  exact ⟨f, built, by rw [value]⟩

theorem compileMutArray_check {k r : Cde.Scalar} {name : String}
    {p : CdeTop.MutArrayKernel k r} {f : AArch64.Function}
    (compiled : compileMutArray name p = .ok f) : AArch64.Module.check #[f] = .ok () := by
  obtain ⟨_, _, emit⟩ := CdeTop.exists_of_bind_eq_ok compiled
  obtain ⟨_, _, out⟩ := CdeTop.exists_of_bind_eq_ok emit
  change AArch64.Module.verify (fun fn => #[fn]) _ = .ok f at out
  exact (AArch64.Module.verify_ok.mp out).2

theorem compileMutArray_layout {k r : Cde.Scalar} {name : String}
    {p : CdeTop.MutArrayKernel k r} {f : AArch64.Function}
    (compiled : compileMutArray name p = .ok f) : AArch64.CodeLayout.Checked f.code := by
  simpa [AArch64.Module.program] using AArch64.Module.checked_layout (compileMutArray_check compiled)

end LeanGen.AArch64Cde
