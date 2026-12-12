import LeanGenX64.Compiler
import LeanGen.Semantics.Proc

/-! Unpack the x86-64 linker for an arbitrary signature. The recorded definition
is the same one that the source interpreter validates. -/

set_option autoImplicit false
namespace LeanGen.X64Cde
open X64 (generator)
open CdeTop (Kernel Param)

private theorem standalone {ps : List Param} {r : Cde.Scalar} {name : String}
    {p : Kernel ps r} {program : X64.Module}
    (compiled : compileKernel name p = .ok program) :
    ∃ sym, top.bindProc #[] name (p top) = .ok sym ∧ program = #[sym.value.function] := by
  unfold compileKernel Native.Generator.compileKernel Native.Generator.compileModule at compiled
  obtain ⟨⟨ref, entries⟩, linked, result⟩ := CdeTop.exists_of_bind_eq_ok compiled
  unfold CdeTop.Module.link Kernel.define at linked
  obtain ⟨⟨_, _⟩, built, checked⟩ := CdeTop.exists_of_bind_eq_ok linked
  rw [CdeTop.linkWith_define] at built
  obtain ⟨sym, bound, exports⟩ := CdeTop.exists_of_bind_eq_ok built
  cases exports
  obtain ⟨_, _, out⟩ := CdeTop.exists_of_bind_eq_ok checked
  cases out
  refine ⟨sym, bound, ?_⟩
  simp only [Native.Generator.compileEntries, Array.map_singleton] at result
  change X64.Module.verify id #[sym.value.function] = .ok program at result
  unfold X64.Module.verify at result
  cases h : X64.Module.check (id #[sym.value.function]) with
  | error msg => rw [h] at result; contradiction
  | ok u => rw [h] at result; exact (Except.ok.inj result).symm

/-- All signatures take the same source validation path. This includes kernels
that use stack slots, mutable locals, control flow and numeric helpers. -/
theorem kernelProgram_source {ps : List Param} {r : Cde.Scalar} {name : String}
    {p : Kernel ps r} {program : Program} (compiled : kernelProgram name p = .ok program) :
    Semantics.runKernel name p = .ok (Semantics.kernelFunction p) ∧
    ∃ f : X64.Function, program = X64.lower f.code.toArray ∧
      (X64.leaf? ⟨name, ps, r, (p top).describe {}⟩ = some f ∨
       (X64.leaf? ⟨name, ps, r, (p top).describe {}⟩ = none ∧
        X64.Build.function name (.scalar r) (p generator.target).run = .ok f)) := by
  change (compileKernel name p).bind _ = _ at compiled
  obtain ⟨fs, linked, out⟩ := CdeTop.exists_of_bind_eq_ok compiled
  obtain ⟨sym, bound, rfl⟩ := standalone linked
  refine ⟨?_, sym.value.function, ?_, ?_⟩
  · apply Semantics.runKernel_of_validate
    have same : Semantics.describeKernel p (fun _ => 0) = (p top).describe :=
      funext (Semantics.describeKernel_eq p (fun _ => 0))
    rw [same]
    simpa only [CdeTop.Link.contains_empty] using CdeTop.Link.validate_of_bind
      (C := generator.target) (interpret := @Native.Generator.interpret generator)
      (scope := #[]) (symbol := sym) bound
  · have eq := (X64.prepare_ok.mp out).1
    simpa [X64.Module.plan, Native.Module.directives] using eq
  · have impl := CdeTop.Link.bind_value_of_ok (C := generator.target)
      (interpret := @Native.Generator.interpret generator)
      (scope := #[]) (name := name) (proc := p top) (symbol := sym) bound
    unfold Native.Generator.interpret at impl
    rw [show generator.leaf? = X64.leaf? from rfl] at impl
    cases h : X64.leaf? ⟨name, ps, r, (p top).describe {}⟩ with
    | some f =>
      rw [h] at impl
      exact .inl (congrArg some (congrArg Native.Generator.Symbol.function (Except.ok.inj impl)))
    | none =>
      rw [h, CdeTop.Link.lower_kernel p generator.target generator.variables
        (@Native.Generator.interpret generator) {}] at impl
      change generator.bindFunction name (p generator.target) = .ok sym.value at impl
      unfold Native.Generator.bindFunction at impl
      obtain ⟨f, built, eq⟩ := CdeTop.exists_of_bind_eq_ok impl
      have value : f = sym.value.function := congrArg Native.Generator.Symbol.function (Except.ok.inj eq)
      exact .inr ⟨rfl, by rw [← value]; exact built⟩

end LeanGen.X64Cde
