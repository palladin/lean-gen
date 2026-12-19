import LeanGen.VerifiedCCde.Preservation.ObjectFrame

/-! A C write through an alias updates exactly the Cde location. Only
lexically distinct root cells need distinct blocks. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Cde (Ty Dim Region Location Suffix)
open VerifiedCC.Spike (AByte)

def height : Region → Nat
  | .empty => 0
  | .local _ r => height r + 1

def Distinct (Γ : Atlas) :=
  ∀ {r s : Region} {p q : Place}, Γ.roots r = some p → Γ.roots s = some q → p.b = q.b → r = s

variable {env : Dim.Env} {Γ : Atlas} {w : World} {m m' : Mem} {r ρ : Region}
    {t : Ty} {p : Place} {loc : Ref env r t} {st : r.denoteIn env}
    {y : t.denoteIn env} {lo : Nat} {bs : List AByte}

theorem suffix_height (path : Suffix r ρ) : height r ≤ height ρ := by
  induction path with
  | here => exact Nat.le_refl _
  | under _ ih => exact Nat.le.step ih

theorem Alias.origin (h : Alias env Γ loc p) :
    ∃ home q, height home ≤ height r ∧ Γ.roots home = some q ∧ p.b = q.b := by
  induction h with
  | root found => exact ⟨_,_,Nat.le_refl _,found,rfl⟩
  | outer _ _ ih =>
    obtain ⟨home,q,le,get,eq⟩ := ih
    exact ⟨home,q,Nat.le.step le,get,eq⟩
  | field _ _ _ _ ih | element _ _ _ _ ih => exact ih

theorem Stack.frame (live : Stack env Γ w m r st)
    (same : ∀ home q, height home ≤ height r → Γ.roots home = some q → m'.blocks q.b = m.blocks q.b) :
    Stack env Γ w m' r st := by
  induction r using Region.rec (motive_1 := fun _ => True) with
  | empty => trivial
  | «local» t r _ ih =>
    obtain ⟨⟨p,sz,found,cell⟩,rest⟩ := live
    refine ⟨⟨_,_,found,cell.frame (same _ _ (Nat.le_refl _) found)⟩,ih rest ?_⟩
    exact fun _ _ le => same _ _ (Nat.le.step le)

  | _ => trivial

theorem Alias.write (h : Alias env Γ loc p) (unique : Distinct Γ)
    (live : Stack env Γ w m r st)
    (hit : Change env Γ w m lo bs t (loc.get st) y p) :
    Stack env Γ w (writeBytes m p.b lo bs) r (loc.set y st) := by
  induction h with
  | @root r t p found =>
    obtain ⟨⟨_,sz,get,cell⟩,tail⟩ := live
    rw [found] at get
    cases get
    obtain ⟨_,_,new⟩ := hit sz cell
    refine ⟨⟨_,_,found,new⟩,tail.frame ?_⟩
    intro home q le entry
    apply write_other
    intro same
    have eq := unique entry found same
    rw [eq,height] at le
    omega
  | @outer r t loc p cell a ih =>
    obtain ⟨⟨q,_,get,x⟩,tail⟩ := live
    refine ⟨⟨_,_,get,x.frame (write_other ?_)⟩,ih tail hit⟩
    intro same
    obtain ⟨home,z,le,entry,eq⟩ := a.origin
    have homeEq := unique get entry (same.trans eq)
    rw [← homeEq,height] at le
    omega
  | field sel _ ty mb ih =>
    unfold fieldRef at *
    rw [field_get] at hit
    rw [field_set]
    exact ih live (Change.member sel ty mb hit)
  | element i _ step size ih => exact ih live (Change.element i step size hit)

end LeanGen.VerifiedCCde.Preservation
