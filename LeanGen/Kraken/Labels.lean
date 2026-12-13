module

public import Kraken.Layout

/-! Resolve a label in a Kraken program for either instruction set. -/

set_option autoImplicit false

namespace LeanGen.Native

/-- Label uniqueness makes the first matching directive the one at the known index. -/
public theorem find_label {Instr Const : Type} {p : Kraken.Program Instr Const}
    {j : Nat} {name : String} (hd : p[j]? = some (.label name))
    (unique : (Kraken.Program.labels p).Nodup) :
    p.findIdx? (·.isLabel name) = some j := by
  induction p generalizing j with
  | nil => simp at hd
  | cons a p ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hd
      subst a
      simp [List.findIdx?_cons, Kraken.Directive.isLabel]
    | succ j =>
      simp only [List.getElem?_cons_succ] at hd
      have inside : name ∈ Kraken.Program.labels p := by
        apply List.mem_filterMap.mpr
        exact ⟨_, List.mem_of_getElem? hd, rfl⟩
      have previous : (Kraken.Program.labels p).Nodup := by
        cases a with
        | label l => exact (List.nodup_cons.mp (show (l :: Kraken.Program.labels p).Nodup from unique)).2
        | _ => exact unique
      rw [List.findIdx?_cons, ih hd previous]
      have miss : a.isLabel name = false := by
        cases a with
        | label l =>
          change (l :: Kraken.Program.labels p).Nodup at unique
          have ne : l ≠ name := fun eq => (List.nodup_cons.mp unique).1 (eq.symm ▸ inside)
          simp [Kraken.Directive.isLabel, ne]
        | _ => rfl
      rw [miss]
      rfl

end LeanGen.Native
