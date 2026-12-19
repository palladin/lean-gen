import LeanGen.VerifiedCCde.Preservation.Environment

/-! Allocate the temporaries of a captured expression and return to its
parent scope. Only the bindings up to the start of the expression and
the parent's active slots have to survive. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

structure Workspace (w : World) (base : Nat) (root : Store) (cut : Nat)
    (names : List String) (P : Assertion) : Prop where
  working : ∀ f, P f → Working w base root f
  slots : ∀ f, P f → ∀ id ∈ names, ∃ b, Active w base f id b
  frame : ∀ f g, P f → Working w base root g → Keeps base cut f g →
    Retains w base names f g → P g

def LocalNames (root : Store) (names : List String) :=
  ∀ id ∈ names, ∃ v, v.name = id ∧ root.act.localVar v.name = some v ∧ PlainLocal v

def enterScope (w : World) (base : Nat) (P : Assertion) (names : List String) (ids : List Nat) :
    Assertion := fun f => P f ∧ Occupied w base f names ids

variable {w : World} {base b cut lo hi : Nat} {f root : Store} {s t : Context}
    {v : LocalVar} {names new : List String} {P : Assertion} {ids : List Nat}

theorem LocalNames.allocate (h : LocalNames root new) (lp : LP64 w) (work : Working w base root f)
    (grow : NewNames lo hi new) :
    ∃ a m bs, AllocLocals w.program f.act f.mem new a m bs ∧
      let g : Store := ⟨a,m,f.log⟩
      Working w base root g ∧ Keeps base lo f g ∧ Occupied w base g new bs ∧
      ∀ id, id ∉ new → ∀ b, Active w base f id b → Active w base g id b := by
  induction new generalizing f with
  | nil => exact ⟨_,_,_,.nil,work,.refl ..,.nil,fun _ _ _ a => a⟩
  | cons id rest ih =>
    obtain ⟨v,rfl,decl,plain⟩ := h id (by simp)
    obtain ⟨i,le,_,name⟩ := grow.fresh v.name (by simp)
    obtain ⟨outside,nodup⟩ := List.nodup_cons.mp grow.unique
    have lookup := work.declared decl
    obtain ⟨a,m,bs,alloc,post,keep,occ,protect⟩ := ih
      (fun x mem => h x (List.mem_cons_of_mem _ mem)) (work.reserve lp plain)
      ⟨nodup,fun x mem => grow.fresh x (List.mem_cons_of_mem _ mem)⟩
    refine ⟨_,_,_,plain.allocate lp work.act lookup alloc,post,
      (work.act.keeps name le _ _).trans keep,
      .cons (protect _ outside _ (.reserve lp work.act plain lookup)) occ,?_⟩
    intro x absent b active
    obtain ⟨ne,none⟩ := not_or.mp (mt List.mem_cons.mpr absent)
    exact protect x none b (active.reserveOther ne work.act)

theorem Occupied.keeps (h : Occupied w base f new ids) (act : Activation base f)
    (grow : NewNames lo hi new) : Keeps base lo f (f.release ids) := by
  refine ⟨rfl,rfl,fun _ _ => rfl,?_⟩
  intro b prior
  apply freeAll_other
  intro mem
  obtain ⟨id,here,a⟩ := h.inverse mem
  obtain ⟨i,le,_,rfl⟩ := grow.fresh id here
  exact act.fresh a.1 le a.bound prior

theorem Workspace.nested (h : Workspace w base root cut names P)
    (ids : List Nat) (new : List String) :
    Workspace w base root cut (names ++ new) (enterScope w base P new ids) := by
  refine ⟨fun f pre => h.working f pre.1,?_,?_⟩
  · intro f pre id mem
    rcases List.mem_append.mp mem with old | added
    · exact h.slots f pre.1 id old
    obtain ⟨b,_,a⟩ := pre.2.cover added
    exact ⟨b,a⟩
  · intro f g pre next keep slots
    exact ⟨h.frame f g pre.1 next keep (slots.restrict (by simp)),
      pre.2.retain (slots.restrict (by simp))⟩

theorem Workspace.capture (h : Workspace w base root cut names P) (lp : LP64 w)
    (start : cut ≤ s.locals.size) (decl : LocalNames root t.block.names.toList)
    (grow : NewNames s.locals.size t.locals.size t.block.names.toList)
    (outside : ∀ id ∈ names, id ∉ t.block.names.toList) (dst : v.name ∈ names) :
    CaptureFrame w base P s t v (enterScope w base P t.block.names.toList) := by
  refine ⟨?_,fun _ _ pre => pre.1,?_⟩
  · intro f pre
    obtain ⟨a,m,bs,alloc,work,keep,occ,stable⟩ :=
      decl.allocate lp (h.working f pre) grow
    exact ⟨a,m,bs,alloc,keep,h.frame _ _ pre work (keep.restrict start)
      (fun id mem => stable id (outside id mem)),occ⟩
  · rintro ids f ⟨pre,occ⟩
    have ready := h.working f pre
    have keep := occ.keeps ready.act grow
    refine ⟨h.frame _ _ pre (ready.release occ grow.unique) (keep.restrict start) ?_,keep,
      fun _ eq => occ.separate ready.act eq (outside _ dst)⟩
    exact fun id mem _ a => a.release (occ.separate ready.act a.bound (outside _ mem))

theorem Workspace.reserved (h : Workspace w base root cut names P)
    (lp : LP64 w) (plain : PlainLocal v) (start : cut ≤ lo) (name : v.name = s!"v{hi}") (later : lo ≤ hi)
    (decl : root.act.localVar v.name = some v) (active : v.name ∈ names) :
    Reserved w base lo P v := by
  constructor
  intro f pre
  obtain ⟨b,slot⟩ := h.slots f pre _ active
  have work := h.working f pre
  have fresh := work.act.fresh slot.1 later (name ▸ slot.bound)
  refine ⟨b,slot.auto lp plain (work.declared decl),fresh,?_⟩
  intro bs _
  refine h.frame _ _ pre (work.replace slot.1 bs) ((Keeps.replace fresh).restrict start) ?_
  exact fun _ _ _ a => a.write _ _

theorem Workspace.service (h : Workspace w base root cut names P)
    {u : Context} {name : String} (lp : LP64 w) (host : Runtime w base root u)
    (start : cut ≤ s.locals.size) (decl : root.act.localVar (temporary s).name = some (temporary s))
    (active : (temporary s).name ∈ names) (valid : serviceName name) (use : Uses u name) :
    Service w base P s name := by
  intro f pre x y z
  have work := h.working f pre
  obtain ⟨b,slot⟩ := h.slots f pre _ active
  obtain ⟨home,imp⟩ := host.service name valid use f work.act work.future x y z
  have fresh := work.act.fresh slot.1 (Nat.le_refl s.locals.size) slot.bound
  refine ⟨home,b,imp,slot.slot lp (work.declared decl),fresh,?_⟩
  intro result
  have kept : Keeps base s.locals.size f
      (f.snapshotResult w name home [x,y,z] b result) := .helper fresh
  refine h.frame _ _ pre ?_ (kept.restrict start) ?_
  · rw [Store.snapshot_as_replace]
    exact (work.respond valid imp result).replace slot.1 _
  · intro id mem d old
    rw [Store.snapshot_as_replace]
    exact (old.frame (g := f.responded w name home [x,y,z] result) rfl rfl rfl rfl).write _ _

theorem Workspace.resume {g : Store} (h : Workspace w base root cut names P)
    (start : cut ≤ lo) (pre : P f) (r : Restores w f g) :
    P g ∧ Keeps base lo f g := by
  obtain ⟨act,future⟩ := h.working f pre
  have work : Working w base root g :=
    ⟨⟨r.memory, Nat.le_trans act.below r.changes.next,
      fun eq => Nat.lt_of_lt_of_le (act.bound (by rwa [← r.act])) r.changes.next,
      fun l u => act.unique (by rwa [← r.act]) (by rwa [← r.act])⟩,future.resume r⟩
  have keep : Keeps base lo f g := by
    refine ⟨by rw [r.act],by rw [r.act],fun _ _ => by rw [r.act],?_⟩
    rintro b (lt | ⟨_,_,bound⟩)
    · exact r.blocks b (Nat.lt_of_lt_of_le lt act.below)
    · exact r.blocks b (act.bound bound)
  refine ⟨h.frame f g pre work (keep.restrict start) ?_,keep⟩
  intro id _ b a
  exact a.frame keep.body keep.unit (by rw [r.act]) (r.blocks b (act.bound a.bound))

end LeanGen.VerifiedCCde.Preservation
