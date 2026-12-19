import LeanGen.VerifiedCCde.Preservation.ModuleFunction

/-! Follow the CdeTop linker to the procedure actions that were actually translated. Typed references can only refer to previous definitions. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open CdeTop (Symbols Prototype Declared OpenKernel References)

abbrev Definitions := Array (CdeTop.Entry top.Symbol)

def exportFunction (e : CdeTop.Entry top.Symbol) : Except String Function :=
  match e.symbol.value with
  | .defined f => pure f
  | .imported name => throw s!"Cannot export imported symbol {name}"

private theorem list_image {α : Type _} {β : Type} {fn : α → Except String β} {xs : List α} {ys : List β}
    (ok : xs.mapM fn = .ok ys) :
    (∀ y, y ∈ ys ↔ ∃ x ∈ xs, fn x = .ok y) ∧ (∀ x ∈ xs, ∃ y ∈ ys, fn x = .ok y) := by
  induction xs generalizing ys with
  | nil => cases ok; simp
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    cases hx : fn x with
    | error err => rw [hx] at ok; contradiction
    | ok val =>
      cases ht : xs.mapM fn with
      | error err => rw [hx,ht] at ok; contradiction
      | ok tail =>
        rw [hx,ht] at ok
        cases ok
        obtain ⟨image,all⟩ := ih ht
        constructor
        · intro y
          simp only [List.mem_cons,image]
          constructor
          · rintro (rfl | ⟨x,mem,eq⟩)
            · exact ⟨_,.inl rfl,hx⟩
            · exact ⟨x,.inr mem,eq⟩
          · rintro ⟨z,rfl|mem,eq⟩
            · rw [hx] at eq
              exact .inl (Except.ok.inj eq).symm
            · exact .inr ⟨z,mem,eq⟩
        · intro a mem
          rcases List.mem_cons.mp mem with rfl | m
          · exact ⟨_,List.mem_cons_self,hx⟩
          · obtain ⟨z,mem,eq⟩ := all _ m
            exact ⟨z,List.mem_cons_of_mem _ mem,eq⟩

theorem mapM_members {α : Type _} {β : Type} {fn : α → Except String β} {xs : Array α} {ys : Array β}
    (ok : xs.mapM fn = .ok ys) :
    (∀ y, y ∈ ys ↔ ∃ x ∈ xs, fn x = .ok y) ∧ (∀ x ∈ xs, ∃ y ∈ ys, fn x = .ok y) := by
  rw [Array.mapM_eq_mapM_toList] at ok
  cases h : xs.toList.mapM fn with
  | error err => rw [h] at ok; contradiction
  | ok ys =>
    rw [h] at ok
    cases ok
    simpa using list_image h

theorem moduleFunctions {α : Type} {m : top.Module α} [CdeTop.CheckExport top α] {u : Checked}
    (compiled : compileModule m = .ok u) :
    ∃ value entries fs, m.linkWith @top.bindProc = .ok (value,entries) ∧ compile fs = .ok u ∧
      ∀ fn, fn ∈ fs ↔ ∃ e ∈ entries, exportFunction e = .ok fn := by
  obtain ⟨v,entries,fs,link,mapped,ok⟩ := compileModule_entries compiled
  unfold CdeTop.Module.link at link
  obtain ⟨⟨_,_⟩,built,result⟩ := CdeTop.exists_of_bind_eq_ok link
  obtain ⟨_,_,eq⟩ := CdeTop.exists_of_bind_eq_ok result
  cases eq
  refine ⟨_,_,fs,built,ok,?_⟩
  change entries.mapM exportFunction = .ok fs at mapped
  exact (mapM_members mapped).1

variable {scope : List Prototype} {ps : List CdeTop.Param} {r : Cde.Scalar}

def openBody (name : String) (p : OpenKernel scope ps r)
    (previous : Symbols top.Symbol scope) : Function :=
  ⟨name,r,(p.build target (fun {_} i => (previous i).value)).run⟩

theorem bound_open (p : OpenKernel scope ps r) (previous : Symbols top.Symbol scope)
    {name : String} {sym : top.Symbol ps r}
    (bound : top.bindProc (Symbols.entries scope previous) name (p.build top previous) = .ok sym) :
    let describe := (p.build top previous).describe
    CdeTop.Link.validate (CdeTop.Link.contains (Symbols.entries scope previous))
      name ps r describe = .ok () ∧
    sym.definition = ⟨name,ps,r,describe {}⟩ ∧
    sym.value = Symbol.defined (openBody name p previous) := by
  refine ⟨CdeTop.Link.validate_of_bind (C := target) bound,
    CdeTop.Link.definition_of_bind (C := target) bound,?_⟩
  have impl := CdeTop.Link.bind_value_of_ok (C := target) (scope := Symbols.entries scope previous)
    (name := name) (proc := p.build top previous) (symbol := sym) bound
  change Except.ok (@Symbol.defined ps r
    ⟨name,r,((p.build top previous).lower {}).run⟩) = _ at impl
  unfold top at impl
  rw [CdeTop.Link.lower_open] at impl
  exact (Except.ok.inj impl).symm

end LeanGen.VerifiedCCde.Preservation
