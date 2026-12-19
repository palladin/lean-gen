import LeanGen.VerifiedCCde.Preservation.Changes
import LeanGen.VerifiedCCde.Preservation.Temporary
import LeanGen.VerifiedCCde.Preservation.Names
import LeanGen.VerifiedCCde.Preservation.NumericCalls
import LeanGen.VerifiedCCde.Preservation.CheckedSize

/-! Recover the resources needed by an expression from the actual builder
contexts. A composite expression supplies the resources of both operands. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

def Uses (s : Context) (name : String) : Prop :=
  ∃ decl ∈ s.imports, decl.name = name

structure Extends (s t : Context) : Prop where
  params : t.params = s.params
  dimensions : t.dimensions = s.dimensions
  locals : List.IsPrefix s.locals.toList t.locals.toList
  composites : s.composites = t.composites
  names : List.IsPrefix s.block.names.toList t.block.names.toList
  statements : List.IsPrefix s.block.statements.toList t.block.statements.toList
  uses : ∀ name, Uses s name → Uses t name
  added : Added s t
  numbered : Numbered s t

variable {s t u : Context} {name : String} {ty : FunType} {w : World} {base : Nat}
    {P : Assertion} {a b c e : Expr}

theorem Extends.refl (s : Context) : Extends s s :=
  ⟨rfl, rfl, List.prefix_refl _, rfl, List.prefix_refl _, List.prefix_refl _, fun _ h => h,
    .same rfl,.same rfl⟩

theorem Extends.size (h : Extends s t) : s.locals.size ≤ t.locals.size := by
  simpa using h.locals.length_le

theorem Extends.trans (l : Extends s t) (r : Extends t u) : Extends s u :=
  ⟨r.params.trans l.params, r.dimensions.trans l.dimensions, l.locals.trans r.locals,
    l.composites.trans r.composites, l.names.trans r.names, l.statements.trans r.statements,
    fun _ h => r.uses _ (l.uses _ h),l.added.trans r.added l.size r.size l.statements r.statements,
    l.numbered.trans r.numbered r.locals⟩

theorem Extends.emit {stmt : Stmt} (ok : VerifiedCCde.emit stmt s = .ok ((),t)) :
    Extends s t := by
  change Except.ok ((), { s with block.statements := s.block.statements.push stmt }) = _ at ok
  cases ok
  exact { Extends.refl s with statements := ⟨[stmt], by simp⟩,added := .same rfl }

theorem Extends.declare (s : Context) (v : LocalVar) (steps : Array InitStep)
    (name : v.name = s!"v{s.locals.size}") (plain : PlainLocal v) :
    Extends s (declared s v steps) := by
  exact ⟨rfl, rfl, ⟨[v], by simp [declared]⟩, rfl,
    ⟨[v.name], by simp [declared]⟩, ⟨[.init v.name steps], by simp [declared]⟩, fun _ h => h,
    .declare name steps,.declare name plain steps⟩

theorem Extends.importing (s : Context) (name : String) (ty : FunType) :
    Extends s (Preservation.importing s name ty) := by
  unfold Preservation.importing
  split
  · exact .refl _
  refine ⟨rfl, rfl, List.prefix_refl _, rfl, List.prefix_refl _, List.prefix_refl _, ?_, .same rfl, .same rfl⟩
  rintro _ ⟨d, mem, rfl⟩
  exact ⟨d, by simp [mem], rfl⟩

theorem Uses.importing (s : Context) (name : String) (ty : FunType) :
    Uses (Preservation.importing s name ty) name := by
  unfold Preservation.importing
  split
  · rename_i h
    simp at h
    obtain ⟨i, lt, eq⟩ := h
    exact ⟨_, Array.getElem_mem lt, eq⟩
  · exact ⟨declaration name ty, by simp, rfl⟩

theorem Extends.ensure (ok : VerifiedCCde.ensure a s = .ok ((), t)) :
    Extends s t ∧ Uses t "abort" := by
  change (requireFunction "abort" abortType >>= fun _ => VerifiedCCde.emit (checkStmt a)) s = _ at ok
  obtain ⟨_, d, marked, em⟩ := bind_ok ok
  rw [requireFunction_eq] at marked
  cases marked
  have grow := Extends.emit em
  exact ⟨(Extends.importing ..).trans grow, grow.uses _ (Uses.importing ..)⟩

theorem Extends.helper (ok : VerifiedCCde.helper name a b c s = .ok (e,t)) :
    Extends s t ∧ Uses t name ∧ temporary s ∈ t.locals ∧ (temporary s).name ∈ t.block.names := by
  obtain ⟨rfl, rfl⟩ := helper_ok ok
  have more := Extends.declare (Preservation.importing s name helperType)
    (temporary s) #[.store #[] (helperExpr name a b c)]
    (by unfold Preservation.importing; split <;> rfl) ⟨by change decide (word = word) = true; simp, fun _ => rfl,rfl⟩
  exact ⟨(Extends.importing ..).trans more, more.uses _ (Uses.importing ..),
    by simp [initialized,declared], by simp [initialized,declared]⟩

def serviceName (name : String) : Prop :=
  name = "lean_gen_cast" ∨ name = "lean_gen_f32" ∨ name = "lean_gen_f64"

/-- The state before and after a nested C block. The names of the
enclosing expression are preserved on both entry and exit. -/
structure CaptureFrame (w : World) (base : Nat) (P : Assertion) (s t : Context)
    (v : LocalVar) (Q : List Nat → Assertion) : Prop where
  enter : ∀ f, P f → ∃ a m bs,
    AllocLocals w.program f.act f.mem t.block.names.toList a m bs ∧
    Keeps base s.locals.size f ⟨a,m,f.log⟩ ∧ Q bs ⟨a,m,f.log⟩
  parent : ∀ bs f, Q bs f → P f
  leave : ∀ bs f, Q bs f → P (f.release bs) ∧ Keeps base s.locals.size f (f.release bs) ∧
    ∀ id, f.act.locals v.name = some id → id ∉ bs

/-- A callee may allocate and retire its own automatic storage. Returning
restores the caller's activation and preserves all pre-existing blocks. -/
structure Restores (w : World) (f g : Store) : Prop where
  act : g.act = f.act
  memory : ReadyMemory g.mem
  changes : Changes w f.mem.next f.mem g.mem
  blocks : ∀ b, b < f.mem.next → g.mem.blocks b = f.mem.blocks b

abbrev Inventory := Assertion → Context → Context → Prop

/-- Resource facts for a builder interval. Recursion here is only over
the scopes of declarations. None of these facts mentions execution of an
expression, its source value or a simulated C result. -/
structure Stock (w : World) (base : Nat) (has : Inventory) (P : Assertion) (s t : Context) : Prop where
  left : ∀ {d}, Extends d t → has P s d
  right : ∀ {d}, Extends s d → has P d t
  abort : Uses t "abort" → ∀ f, P f → AbortAvailable w f
  service : ∀ c name, serviceName name → Uses t name →
    s.locals.size ≤ c.locals.size → temporary c ∈ t.locals → (temporary c).name ∈ t.block.names →
    Service w base P c name

  resume : ∀ f g, P f → Restores w f g → P g ∧ Keeps base s.locals.size f g
  result : ∀ v : LocalVar, v.name = s!"v{s.locals.size}" → PlainLocal v →
    v ∈ t.locals → v.name ∈ t.block.names → Reserved w base s.locals.size P v
  pureBranches : ∀ {d m}, Extends (inner s) d → Extends (inner d) m →
    d.block.statements.isEmpty → m.block.statements.isEmpty → t = restored s m →
    has P (inner s) d ∧ has P (inner d) m
  branches : ∀ {d m v}, Extends (inner s) d → Extends (inner d) m →
    v.name = s!"v{m.locals.size}" → PlainLocal v →
    t.locals = m.locals.push v → t.block.names = s.block.names.push v.name →
    t.imports = m.imports →
    Reserved w base s.locals.size P v ∧
      (∃ Q, CaptureFrame w base P s d v Q ∧ ∀ bs, has (Q bs) (inner s) d) ∧
      (∃ Q, CaptureFrame w base P d m v Q ∧ ∀ bs, has (Q bs) (inner d) m)

def Supply (w : World) (base : Nat) (P : Assertion) (s t : Context) :=
  ∃ has : Inventory, has P s t ∧ ∀ {Q c d}, has Q c d → Stock w base has Q c d

theorem Supply.stock (h : Supply w base P s t) :
    Stock w base (Supply w base) P s t := by
  obtain ⟨has,yes,closed⟩ := h
  have lift : ∀ {Q c d}, has Q c d → Supply w base Q c d := fun ok => ⟨has,ok,closed⟩
  have avail := closed yes
  refine ⟨fun h => lift (avail.left h),fun h => lift (avail.right h),avail.abort,avail.service,avail.resume,avail.result,?_,?_⟩
  · intro d m a b c e eq
    obtain ⟨l,r⟩ := avail.pureBranches a b c e eq
    exact ⟨lift l,lift r⟩
  · intro d m v a b name addr locals names imports
    obtain ⟨res,⟨L,enter,ls⟩,R,leave,rs⟩ := avail.branches (v := v) a b name addr locals names imports
    exact ⟨res,⟨L,enter,fun bs => lift (ls bs)⟩,R,leave,fun bs => lift (rs bs)⟩

theorem Supply.left (h : Supply w base P s u) (r : Extends t u) : Supply w base P s t :=
  h.stock.left r

theorem Supply.right (h : Supply w base P s u) (l : Extends s t) : Supply w base P t u :=
  h.stock.right l

theorem Supply.abort (h : Supply w base P s t) (use : Uses t "abort") :
    ∀ f, P f → AbortAvailable w f := h.stock.abort use

theorem Supply.helper (h : Supply w base P s t) (valid : serviceName name)
    (ok : VerifiedCCde.helper name a b c s = .ok (e,t)) : Service w base P s name := by
  obtain ⟨_, used, decl, active⟩ := Extends.helper ok
  exact h.stock.service s name valid used (Nat.le_refl _) decl active

end LeanGen.VerifiedCCde.Preservation
