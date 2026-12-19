import LeanGen.VerifiedCCde.Preservation.Let

/-! A binding extends the address map. On exit, Live excludes every reference to the disappearing cell, including references inside aggregates. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Cde (Region Ty Dim Suffix Field Live)

def Atlas.push (Γ : Atlas) (s : Region) (p : Place) : Atlas :=
  { Γ with roots := fun r => if r = s then some p else Γ.roots r }

def Supports (Γ Δ : Atlas) (ρ : Region) :=
  ∀ r p, height r ≤ height ρ → Γ.roots r = some p → Δ.roots r = some p

def CanMove (Γ Δ : Atlas) (t : Ty) : Prop :=
  (∀ r, Supports Γ Δ r) ∨ ∃ ρ, Live ρ t ∧ Supports Γ Δ ρ

variable {env : Dim.Env} {Γ Δ : Atlas} {w : World} {m : Mem} {r ρ : Region}
    {t u : Ty} {p q : Place} {loc : Ref env r t} {x : t.denoteIn env}
    {sz : Nat} {f : Store} {e : Expr}

theorem Supports.restrict (h : Supports Γ Δ ρ) (le : height r ≤ height ρ) :
    Supports Γ Δ r := fun _ _ lt => h _ _ (Nat.le_trans lt le)

theorem Alias.move (h : Alias env Γ loc p) (eq : Γ.layouts = Δ.layouts)
    (keep : Supports Γ Δ r) : Alias env Δ loc p := by
  induction h with
  | root found => exact .root (keep _ _ (Nat.le_refl _) found)
  | outer cell _ ih => exact .outer cell (ih (keep.restrict (Nat.le_succ _)))
  | field sel _ ty mb ih => exact .field sel (ih keep) ty (eq ▸ mb)
  | element i _ step size ih => exact .element i (ih keep) step (eq ▸ size)

theorem CanMove.element {n : Dim} (h : CanMove Γ Δ (.array n t)) : CanMove Γ Δ t := by
  rcases h with all | ⟨r,h,ok⟩
  · exact .inl all
  · cases h with | array live => exact .inr ⟨r,live,ok⟩

theorem CanMove.field (h : CanMove Γ Δ t) (sel : Field t u) : CanMove Γ Δ u := by
  rcases h with all | ⟨r,h,ok⟩
  · exact .inl all
  refine .inr ⟨r,?_,ok⟩
  induction sel with
  | here => cases h with | member a _ => exact a
  | there _ ih => cases h with | member _ b => exact ih b

theorem CanMove.ptr (h : CanMove Γ Δ (.ptr t r)) : Supports Γ Δ r := by
  rcases h with all | ⟨ρ,h,ok⟩
  · exact all r
  · cases h with | ptr path _ => exact ok.restrict (suffix_height path)

theorem Image.move {ty z} (h : Image env Γ w t x ty z) (eq : Γ.layouts = Δ.layouts)
    (keep : CanMove Γ Δ t) : Image env Δ w t x ty z := by
  cases h with
  | scalar rep => exact .scalar rep
  | index fits => exact .index fits
  | fin fits => exact .fin fits
  | bool v => exact .bool v
  | pointer h dt => exact .pointer (h.move eq keep.ptr) dt

theorem Layout.move {id} {parts : Parts t} (h : Layout Γ t id sz parts)
    (eq : Γ.layouts = Δ.layouts) : Layout Δ t id sz parts :=
  ⟨by rw [← eq]; exact h.size,fun field => by rw [← eq]; exact h.get field,
    h.leaf,h.plain,h.fits,h.ordered⟩

theorem Contents.move (h : Contents env Γ w m t x p sz) (eq : Γ.layouts = Δ.layouts)
    (keep : CanMove Γ Δ t) : Contents env Δ w m t x p sz := by
  induction h with
  | atom img dt enc => exact .atom (img.move eq keep) dt enc
  | array step size leaf numeric small within _ ih =>
    exact .array step (eq ▸ size) leaf numeric small within (fun i => ih i keep.element)
  | record ty desc within _ ih =>
    exact .record ty (desc.move eq) within (fun sel => ih sel (keep.field sel))

theorem Stack.move {st : ρ.denoteIn env} (h : Stack env Γ w m ρ st)
    (eq : Γ.layouts = Δ.layouts) (keep : Supports Γ Δ ρ)
    (live : ∀ {r t}, Suffix (.local t r) ρ → Live r t) : Stack env Δ w m ρ st := by
  induction ρ using Region.rec (motive_1 := fun _ => True) with
  | empty => trivial
  | «local» t r _ ih =>
    obtain ⟨⟨p,sz,found,cell⟩,rest⟩ := h
    have outer : Supports Γ Δ r := keep.restrict (Nat.le_succ _)
    exact ⟨⟨_,_,keep _ _ (Nat.le_refl _) found,cell.move eq (.inr ⟨r,live .here,outer⟩)⟩,
      ih rest outer (fun path => live (.under path))⟩
  | _ => trivial

theorem MeaningOf.move (h : MeaningOf env Γ w t f e x) (eq : Γ.layouts = Δ.layouts)
    (keep : ∀ r, Supports Γ Δ r) : MeaningOf env Δ w t f e x := by
  cases t with
  | scalar | bool | index | fin => exact h
  | ptr =>
    obtain ⟨_,alias,dt,addr⟩ := h
    exact ⟨_,alias.move eq (keep _),dt,addr⟩
  | array n t =>
    cases t with
    | scalar => exact h
    | _ =>
      obtain ⟨_,_,addr,data⟩ := h
      exact ⟨_,_,addr,data.move eq (.inl keep)⟩
  | _ =>
    obtain ⟨_,_,addr,data⟩ := h
    exact ⟨_,_,addr,data.move eq (.inl keep)⟩

theorem Supports.pop : Supports (Γ.push (.local t ρ) p) Γ ρ := by
  intro r q le get
  have ne : r ≠ .local t ρ := by rintro rfl; rw [height] at le; omega
  simpa [Atlas.push,ne] using get

theorem Sites.pushes (h : Sites Γ ρ) : ∀ r, Supports Γ (Γ.push (.local t ρ) p) r := by
  intro _ r q _ get
  obtain ⟨path⟩ := h.homes get
  have ne : r ≠ .local t ρ := by
    intro eq
    have le := suffix_height path
    rw [eq,height] at le
    omega
  simpa [Atlas.push,ne] using get

theorem Sites.push (h : Sites Γ ρ) (live : Live ρ t)
    (fresh : ∀ r q, Γ.roots r = some q → p.b ≠ q.b) :
    Sites (Γ.push (.local t ρ) p) (.local t ρ) := by
  constructor
  · intro r s a b l j eq
    simp only [Atlas.push] at l j
    split at l <;> split at j
    · exact ‹r = _›.trans ‹s = _›.symm
    · cases l; exact (fresh _ _ j eq).elim
    · cases j; exact (fresh _ _ l eq.symm).elim
    · exact h.unique l j eq
  · intro r q get
    simp only [Atlas.push] at get
    split at get
    · subst r; exact ⟨.here⟩
    · obtain ⟨path⟩ := h.homes get
      exact ⟨.under path⟩
  · intro r t path
    cases path with
    | here => exact live
    | under outer => exact h.live outer

end LeanGen.VerifiedCCde.Preservation
