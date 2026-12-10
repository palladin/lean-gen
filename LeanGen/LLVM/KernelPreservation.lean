import LeanGen.LLVM.ModulePreservation

set_option autoImplicit false
namespace LeanGen.LLVM.Preservation

/-- Standalone compiler correctness is the one-declaration case of module preservation. -/
theorem kernel_correct {ps : List CdeTop.Param} {r : Cde.Scalar} (p : CdeTop.Kernel ps r) : KernelCorrect p := by
  intro name target ir xs input compiled accepted fits
  let decl : CdeTop.Prototype := ⟨name,ps,r⟩
  let m : CdeTop.KernelModule [decl] := .define decl (p.openIn []) .done
  obtain ⟨f,linked,agrees⟩ := module_correct m .here target ir xs compiled accepted fits
  refine ⟨f,?_,agrees⟩
  let runner := Semantics.runModule (Exports := fun C => CdeTop.Ref C ps r) (p.define name)
  change runner.map (fun ref => (ref.name,ref.symbol.value)) = .ok (name,f) at linked
  change runner.map (fun ref => ref.symbol.value) = .ok f
  cases h : runner with
  | error msg => rw [h] at linked; contradiction
  | ok ref =>
    rw [h] at linked
    exact congrArg Except.ok (congrArg Prod.snd (Except.ok.inj linked))

end LeanGen.LLVM.Preservation
