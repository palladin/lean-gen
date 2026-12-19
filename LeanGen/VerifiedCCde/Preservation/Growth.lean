import LeanGen.VerifiedCCde.Preservation.Return
import LeanGen.VerifiedCCde.Preservation.StorageRules

/-! The static part of statement compilation. It applies also to unreachable
code and to binders whose semantic type has no inhabitants. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

structure Growth (s t : Context) : Prop where
  params : t.params = s.params
  dimensions : t.dimensions = s.dimensions
  locals : List.IsPrefix s.locals.toList t.locals.toList
  layouts : List.IsPrefix s.composites.toList t.composites.toList
  statements : List.IsPrefix s.block.statements.toList t.block.statements.toList
  uses : ∀ name, Uses s name → Uses t name
  added : Added s t
  numbered : ∀ i, s.locals.size ≤ i → ∀ v, t.locals[i]? = some v → v.name = s!"v{i}"

def Builds {α : Type} (x : Build α) : Prop :=
  ∀ ⦃s a t⦄, x s = .ok (a,t) → Growth s t

variable {α β : Type} {s t u : Context} {v : LocalVar} {x : Build α}

theorem Extends.growth (h : Extends s t) : Growth s t :=
  ⟨h.params,h.dimensions,h.locals,by rw [h.composites]; exact List.prefix_refl _,
    h.statements,h.uses,h.added,fun i above v get => (h.numbered i above v get).1⟩

theorem Growth.refl (s : Context) : Growth s s := (Extends.refl _).growth

theorem Growth.size (h : Growth s t) : s.locals.size ≤ t.locals.size := by
  simpa using h.locals.length_le

theorem Growth.trans (l : Growth s t) (r : Growth t u) : Growth s u := by
  refine ⟨r.params.trans l.params,r.dimensions.trans l.dimensions,l.locals.trans r.locals,
    l.layouts.trans r.layouts,l.statements.trans r.statements,
    fun _ h => r.uses _ (l.uses _ h),l.added.trans r.added l.size r.size l.statements r.statements,?_⟩
  intro i le v get
  by_cases next : t.locals.size ≤ i
  · exact r.numbered i next v get
  · have lt := Nat.lt_of_not_ge next
    apply l.numbered i le v
    obtain ⟨tail,eq⟩ := r.locals
    have above : u.locals.toList[i]? = some v := by simpa using get
    rw [← eq,List.getElem?_append_left (by simpa using lt)] at above
    simpa using above

theorem Growth.declare (name : v.name = s!"v{s.locals.size}") (steps : Array InitStep) :
    Growth s (declared s v steps) := by
  refine ⟨rfl,rfl,⟨[v],by simp [declared]⟩,List.prefix_refl _,⟨[.init v.name steps],by simp [declared]⟩,
    fun _ h => h,.declare name steps,?_⟩
  intro i le w get
  obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp get
  simp only [declared,Array.size_push] at lt
  have eq : i = s.locals.size := by omega
  subst i
  simp [declared] at get
  exact get ▸ name

theorem Growth.restore (h : Growth (inner s) t) : Growth s (restored s t) :=
  ⟨h.params,h.dimensions,h.locals,h.layouts,List.prefix_refl _,h.uses,.same rfl,h.numbered⟩

theorem Growth.captured (h : Growth (inner s) t) :
    NewNames s.locals.size t.locals.size t.block.names.toList := by
  obtain ⟨ids,eq,fresh,_⟩ := h.added
  have same : t.block.names.toList = ids := by simpa [inner] using eq
  rw [same]
  exact fresh

theorem Growth.appended (h : Growth s t) : Appends s t (emitted s t) := by
  obtain ⟨code,eq⟩ := h.statements
  have app : Appends s t code := eq.symm
  rw [app.emitted]
  exact app

theorem Growth.table (h : Growth s t) {root : Store} (none : s.locals = #[])
    (params : ParameterNames s) (body : root.act.body = functionBody t) : Table root t := by
  apply Named.table _ _ body
  · intro i v get
    exact h.numbered i (by simp [none]) v get
  · unfold ParameterNames; rw [h.params]; exact params

theorem Growth.left {root : Store} {final : Context} {names : List String}
    (h : Growth t u) (cov : Covers root final names s u) : Covers root final names s t := by
  refine ⟨cov.old,cov.table.restrict h.locals,fun n use => cov.uses n (h.uses n use),?_⟩
  intro id inside
  rw [cov.active id (inside.enlarge (Nat.le_refl _) h.size)]
  obtain ⟨extra,eq,add,_⟩ := h.added
  rw [eq,List.mem_append]
  exact ⟨fun h => h.elim (fun x => x) (fun added => ((add.fresh id added).excludes inside.prior).elim),
    Or.inl⟩

theorem Growth.right {root : Store} {final : Context} {names : List String}
    (h : Growth s t) (cov : Covers root final names s u) : Covers root final names t u := by
  refine ⟨?_,cov.table,cov.uses,fun id inside => cov.active id (inside.enlarge h.size (Nat.le_refl _))⟩
  intro id mem
  obtain ⟨ids,eq,fresh,_⟩ := h.added
  rw [eq,List.mem_append] at mem
  rcases mem with prev | new
  · exact (cov.old id prev).mono h.size
  · exact (fresh.fresh id new).prior

namespace Builds

theorem pure (a : α) : Builds (Pure.pure a) := by
  intro s x t h
  cases (pure_ok h).2
  exact Growth.refl _

theorem fail (msg : String) : Builds (throw msg : Build α) := by
  intro _ _ _ h
  contradiction

theorem bind {y : α → Build β} (h : Builds x) (k : ∀ a, Builds (y a)) :
    Builds (x >>= y) := by
  intro s v t ok
  obtain ⟨a,u,first,last⟩ := bind_ok ok
  exact (h first).trans (k a last)

theorem seq {y : Build β} (h : Builds x) (k : Builds y) : Builds (x *> y) :=
  h.bind fun _ => k

theorem capture (h : Builds x) : Builds (VerifiedCCde.capture x) := by
  rintro s ⟨a,b⟩ t ok
  obtain ⟨d,code,_,rfl⟩ := capture_ok ok
  exact (h code).restore

theorem declare (ty : QualType) (steps : Array InitStep) (addr : Bool) :
    Builds (VerifiedCCde.declare ty steps addr) := by
  intro s a t ok
  obtain ⟨al,_,rfl,rfl⟩ := declare_ok ok
  exact .declare rfl _

theorem snapshot (a : Expr) : Builds (VerifiedCCde.snapshot a) := by
  intro s x t ok
  obtain ⟨al,_,rfl,rfl⟩ := snapshot_ok ok
  exact .declare rfl _

theorem emit (stmt : Stmt) : Builds (VerifiedCCde.emit stmt) := by
  rintro s ⟨⟩ t h
  exact (Extends.emit h).growth

theorem expr {gen : Build Expr} (stable : ∀ {s t e}, gen s = .ok (e,t) → s = t) :
    Builds gen := by
  intro s a t ok
  cases stable ok
  exact Growth.refl _

theorem liftExcept (e : Except String α) : Builds (ofExcept e) := by
  intro s a t ok
  cases (ofExcept_ok ok).1
  exact Growth.refl _

theorem getState : Builds (get : Build Context) := by
  intro s a t ok
  cases ok
  exact Growth.refl _

theorem ofFn {n : Nat} {f : Fin n → Build α} (h : ∀ i, Builds (f i)) :
    Builds (Vector.ofFnM f) := by
  induction n with
  | zero => rw [Vector.ofFnM_zero]; exact pure _
  | succ n ih =>
    rw [Vector.ofFnM_succ]
    exact (ih (f := fun i => f i.castSucc) fun i => h _).bind fun _ =>
      (h _).bind fun _ => pure _

end Builds

end LeanGen.VerifiedCCde.Preservation
