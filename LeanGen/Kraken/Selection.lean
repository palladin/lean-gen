import LeanGen.Kraken.Compiler

/-! Selection is part of the ordinary CdeTop linker. This argument applies
to either instruction set and leaves machine execution to the target proof. -/

set_option autoImplicit false
namespace LeanGen.Native.Generator
open CdeTop

/-- Once a target verifies a module, its functions are the linked symbols
in declaration order. Verification may reject an image but preserves its code. -/
theorem entries_of_compileModule (g : Generator)
    (preserves : ∀ {xs ys : Module g.D}, g.verify id xs = .ok ys → xs = ys)
    {α : Type} (m : g.top.Module α) [CheckExport g.top α] {fs : Module g.D}
    (compiled : g.compileModule m = .ok fs) :
    ∃ value entries, m.linkWith @g.top.bindProc = .ok (value, entries) ∧
      fs = entries.map (·.symbol.value.function) := by
  obtain ⟨⟨_, _⟩, linked, out⟩ := exists_of_bind_eq_ok compiled
  unfold CdeTop.Module.link at linked
  obtain ⟨⟨_, _⟩, built, result⟩ := exists_of_bind_eq_ok linked
  obtain ⟨_, _, eq⟩ := exists_of_bind_eq_ok result
  cases eq
  exact ⟨_, _, built, (preserves out).symm⟩

/-- Linking a single definition yields precisely the procedure bound under its name. -/
theorem symbol_of_compileModule_define (g : Generator)
    (preserves : ∀ {xs ys : Module g.D}, g.verify id xs = .ok ys → xs = ys)
    {ps : List Param} {r : Cde.Scalar} {name : String} {proc : g.Proc ps r}
    {fs : Module g.D} (compiled : g.compileModule (g.top.define name proc) = .ok fs) :
    ∃ sym, g.top.bindProc #[] name proc = .ok sym ∧ fs = #[sym.value.function] := by
  obtain ⟨_, _, built, layout⟩ := g.entries_of_compileModule preserves _ compiled
  rw [linkWith_define] at built
  obtain ⟨sym, bound, exports⟩ := exists_of_bind_eq_ok built
  cases exports
  exact ⟨sym, bound, by simpa using layout⟩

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
