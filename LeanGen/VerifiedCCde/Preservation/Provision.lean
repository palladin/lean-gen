import LeanGen.VerifiedCCde.Preservation.Coverage

/-! Construct the expression resources from the declaration table and
the host contracts. In particular, the host never needs to predict local
allocations in nested branches. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

def Equipped (w : World) (base : Nat) (root : Store) (u : Context) : Inventory := fun P s t =>
  ∃ cut names, cut ≤ s.locals.size ∧ Workspace w base root cut names P ∧ Covers root u names s t

variable {w : World} {base cut : Nat} {root : Store} {P : Assertion} {names : List String}
    {s t u d m : Context} {v : LocalVar}

theorem Workspace.branch (frame : Workspace w base root cut names P) (lp : LP64 w)
    (start : cut ≤ s.locals.size) (build : Extends (inner s) t)
    (table : Table root t) (uses : ∀ name, Uses t name → Uses u name)
    (absent : ∀ id, InRange s.locals.size t.locals.size id → id ∉ names) (dst : v.name ∈ names) :
    ∃ Q, CaptureFrame w base P s t v Q ∧
      ∀ bs, Equipped w base root u (Q bs) (inner s) t := by
  refine ⟨_,frame.capture lp start (build.declarations table) build.captured ?_ dst,?_⟩
  · intro id mem here
    exact absent _ (build.captured.fresh _ here) mem
  · intro bs
    exact ⟨_,_,start,frame.nested _ _,Covers.nested table uses absent⟩

theorem Equipped.stock (lp : LP64 w) (host : Runtime w base root u)
    (h : Equipped w base root u P s t) : Stock w base (Equipped w base root u) P s t := by
  obtain ⟨n,ids,start,frame,cov⟩ := h
  refine ⟨fun right => ⟨n,ids,start,frame,cov.left right⟩,
    fun left => ⟨n,ids,Nat.le_trans start left.size,frame,cov.right left⟩,?_,?_,?_,?_,?_,?_⟩
  · intro used f pre
    have work := frame.working f pre
    exact host.abort (cov.uses _ used) f work.act work.future
  · intro c name valid use le decl active
    have lt := cov.table.index (i := c.locals.size) decl rfl
    have present := (cov.active _ ⟨_,le,lt,rfl⟩).mpr (Array.mem_toList_iff.mpr active)
    exact frame.service lp host (Nat.le_trans start le) (cov.table.local decl)
      present valid (cov.uses _ use)
  · exact fun _ _ pre r => frame.resume start pre r
  · intro v name plain decl active
    have lt := cov.table.index (i := s.locals.size) decl name
    have present := (cov.active _ ⟨_,Nat.le_refl _,lt,name⟩).mpr (Array.mem_toList_iff.mpr active)
    exact frame.reserved lp plain start name (Nat.le_refl _) (cov.table.local decl) present
  · intro d m left right a b same
    subst t
    have le : s.locals.size ≤ d.locals.size := left.size
    have lt : d.locals.size ≤ m.locals.size := right.size
    have table : Table root m := cov.table
    have uses : ∀ name, Uses m name → Uses u name := cov.uses
    have apart : ∀ id, InRange s.locals.size m.locals.size id → id ∉ ids := by
      intro id inside mem
      exact inside.excludes (cov.old id ((cov.active id inside).mp mem))
    have l : Covers root u (ids ++ d.block.names.toList) (inner s) d :=
      .nested (table.restrict right.locals) (fun name use => uses name (right.uses _ use))
        (fun id inL => apart id (inL.enlarge (Nat.le_refl _) lt))
    have r : Covers root u (ids ++ m.block.names.toList) (inner d) m :=
      .nested table uses (fun id inR => apart id (inR.enlarge le (Nat.le_refl _)))
    rw [left.emptyCapture a,List.append_nil] at l
    rw [right.emptyCapture b,List.append_nil] at r
    exact ⟨⟨n,ids,start,frame,l⟩,n,ids,Nat.le_trans start le,frame,r⟩
  · intro d m v left right name plain vars active imports
    have le : s.locals.size ≤ d.locals.size := left.size
    have lt : d.locals.size ≤ m.locals.size := right.size
    have tab : Table root m := cov.table.restrict ⟨[v],by simp [vars]⟩
    have uses : ∀ name, Uses m name → Uses u name := fun key use => cov.uses key
      (by unfold Uses; rw [imports]; exact use)
    have last : m.locals.size < t.locals.size := by simp [vars]
    have dst := (cov.active v.name ⟨_,Nat.le_trans le lt,last,name⟩).mpr
      (by simp [active])
    have absent : ∀ id, InRange s.locals.size m.locals.size id → id ∉ ids := by
      intro id inside mem
      have inside' := inside.enlarge (Nat.le_refl _) (Nat.le_of_lt last)
      have here := (cov.active id inside').mp mem
      rw [active,Array.toList_push,List.mem_append] at here
      rcases here with early | eq
      · exact inside.excludes (cov.old id early)
      · have same := List.mem_singleton.mp eq
        exact prior_disjoint inside.prior (Nat.le_refl _) (same.trans name)
    refine ⟨frame.reserved lp plain start name (Nat.le_trans le lt) (cov.table.local (by simp [vars])) dst,
      frame.branch lp start left (tab.restrict right.locals)
        (fun key use => uses _ (right.uses key use)) ?_ dst,
      frame.branch lp (Nat.le_trans start le) right tab uses ?_ dst⟩
    · exact fun id inL => absent id (inL.enlarge (Nat.le_refl _) lt)
    · exact fun id inR => absent id (inR.enlarge le (Nat.le_refl _))

theorem Workspace.supply (h : Workspace w base root cut names P) (lp : LP64 w)
    (host : Runtime w base root u) (start : cut ≤ s.locals.size)
    (coverage : Covers root u names s t) : Supply w base P s t :=
  ⟨Equipped w base root u, ⟨cut,names,start,h,coverage⟩,fun frame => Equipped.stock lp host frame⟩

end LeanGen.VerifiedCCde.Preservation
