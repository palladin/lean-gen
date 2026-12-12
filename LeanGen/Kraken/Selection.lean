import LeanGen.Kraken.Compiler

/-! Selection is part of the ordinary CdeTop linker. This argument applies
to either instruction set and leaves machine execution to the target proof. -/

set_option autoImplicit false
namespace LeanGen.Native.Generator
open CdeTop

theorem compileKernel_of_leaf (g : Generator) {ps : List Param} {r : Cde.Scalar} {name : String}
    {p : Kernel ps r} {f : Function g.D}
    (valid : Link.validate (fun _ => false) name ps r (p g.top).describe = .ok ())
    (selected : g.leaf? ⟨name, ps, r, (p g.top).describe {}⟩ = some f)
    (accepted : g.verify id #[f] = .ok #[f]) : g.compileKernel name p = .ok #[f] := by
  have check : Link.validate (Link.contains (S := g.target.Symbol) #[])
      name ps r (p g.top).describe = .ok () := by
    rw [Link.contains_empty]
    exact valid
  have chosen : g.interpret #[] ⟨name, ps, r, (p g.top).describe {}⟩ ((p g.top).lower {}) =
      .ok (⟨f⟩ : g.Symbol ps r) := by
    unfold interpret
    rw [selected]
    rfl
  obtain ⟨sym, bound, value, named⟩ := Link.bind_of_validate (C := g.target)
    (interpret := @interpret g) (scope := #[]) (proc := p g.top) check chosen
  have registered := Link.registered_singleton (B := g.target)
    (vars := g.variables) (link := @interpret g) sym
  rw [named] at registered
  change g.top.bindProc #[] name (p g.top) = .ok sym at bound
  unfold compileKernel compileModule Kernel.define CdeTop.Module.link
  rw [CdeTop.linkWith_define, bound]
  simp only [bind, Except.bind, pure, Except.pure]
  dsimp only [CheckExport.check]
  rw [ite_eq_left registered]
  simpa [pure, Except.pure, value, compileEntries] using accepted

end LeanGen.Native.Generator
