import LeanGen.VerifiedCCde.Preservation.Lifetime

/-! Enter a lexical cell and project the enclosing state on return from its body. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Cde (Region Ty Dim Suffix Live Location)
open CdeTop.Operations (Derives)
variable {env : Dim.Env} {M : Session} {Γ : Atlas} {ρ : Region} {t u : Ty}
    {R : Relation env} {s d last : Context} {names : List String} {P : Assertion}
    {v : LocalVar} {steps : Array InitStep} {g start : Store} {p : Place} {e : Expr}
    {n : Nat} {st : ρ.denoteIn env}

abbrev Opened (P : Assertion) (v : LocalVar) (p : Place) : Assertion :=
  fun f => P f ∧ f.act.locals v.name = some p.b

def LocalAddress (M : Session) (v : LocalVar) (p : Place) (e : Expr) :=
  ∀ f, f.act.unit = M.root.act.unit → Resident M.world f v p.b → Points M.world f e p

theorem Domain.push (h : Domain M Γ ρ R s names P) (live : Live ρ t)
    (name : v.name = s!"v{s.locals.size}") (pre : P start) (lo : M.base ≤ p.b)
    (bound : start.act.locals v.name = some p.b)
    (prior : PriorName (declared s v steps).locals.size v.name) :
    Domain M (Γ.push (.local t ρ) p) (.local t ρ) R (declared s v steps) names (Opened P v p) := by
  have fresh := h.fresh pre name lo bound
  have next := h.advance (Growth.declare name steps)
  have old := next.enrich (fun f => f.act.locals v.name = some p.b)
    (fun _ _ _ get keep => (keep.names _ prior).trans get)
    (fun _ _ get _ _ _ _ _ => get)
  refine ⟨h.sites.push live ?_,h.unit,old.workspace,h.linked,?_,old.dims,?_,?_⟩
  · intro r q get eq
    exact fresh (eq.symm ▸ h.roots _ pre get)
  · intro _ _ _ _ var
    obtain ⟨x,a,src,gen,val⟩ := old.bindings var
    exact ⟨x,a,src,gen,fun f ph g keep => MeaningOf.move (Γ := Γ) (val f ph g keep)
      rfl h.sites.pushes⟩
  · intro f ph r q get
    simp only [Atlas.push] at get
    split at get
    · cases get; exact .inr ⟨_,prior,ph.2⟩
    · exact old.roots f ph get
  · intro f ph r q get off bs plain
    simp only [Atlas.push] at get
    split at get
    · cases get
      have work := h.workspace.working f ph.1
      have new := h.fresh ph.1 name lo ph.2
      exact ⟨h.workspace.frame _ _ ph.1
        ⟨work.act.change ..,work.future.write lo off bs⟩
        ⟨rfl,rfl,fun _ _ => rfl,fun _ prior => write_other (by rintro rfl; exact new prior)⟩
        (fun _ _ _ slot => slot.change ..),ph.2⟩
    · exact old.writes f ph get off bs plain

abbrev current (env : Dim.Env) (ρ : Region) (t : Ty) :
    (Source env).Exp (.local t ρ) (.ptr t (.local t ρ)) :=
  fun _ => .ok Location.fst

theorem Domain.opened (h : Domain M Γ ρ R s names P) (live : Live ρ t)
    (space : Span M names s (declared s v steps))
    (name : v.name = s!"v{s.locals.size}") (pre : P start) (lo : M.base ≤ p.b)
    (bound : start.act.locals v.name = some p.b)
    (dt : DataType M.world (ptr p.ty) .ptr 8) (addr : LocalAddress M v p e) :
    Domain M (Γ.push (.local t ρ) p) (.local t ρ)
      (R.bind (current env ρ t) ⟨pure e⟩) (declared s v steps) names (Opened P v p) := by
  obtain ⟨mem,decl,prior⟩ := space.fresh name
  apply (h.push live name pre lo bound prior).bind (t := .ptr t (.local t ρ)) Location.fst e
  intro f ph g keep
  have work := h.workspace.working f ph.1
  obtain ⟨b,slot⟩ := h.workspace.slots f ph.1 _ mem
  have eq := ph.2.symm.trans slot.bound
  cases eq
  have active := slot.frame keep.body keep.unit (keep.names _ prior)
    (keep.blocks _ (.inr ⟨_,prior,ph.2⟩))
  have declared : g.act.localVar v.name = some v := by
    unfold Act.localVar; rw [keep.body]; exact work.declared decl
  exact ⟨_,.root (by simp [Atlas.push]),dt,addr g (keep.unit.trans work.future.unit) (active.resident declared)⟩

abbrev outerResult (env : Dim.Env) (ρ : Region) (t u : Ty)
    (x : u.denoteIn env × (Region.local t ρ).denoteIn env) : u.denoteIn env × ρ.denoteIn env :=
  (x.1,x.2.2)

theorem completion.pop (sites : Sites Γ ρ) (res : Output u)
    {x : u.denoteIn env × (Region.local t ρ).denoteIn env} {k stk cfg}
    (post : completion (env := env) (ρ := .local t ρ)
      (HoldsState env M (Γ.push (.local t ρ) p) (.local t ρ) (Opened P v p)) u x k stk cfg) :
    completion (env := env) (ρ := ρ) (HoldsState env M Γ ρ P) u (outerResult env ρ t u x) k stk cfg := by
  cases res with
  | unit =>
    obtain ⟨g,eq,⟨pre,_⟩,_,tail⟩ := post
    exact ⟨g,eq,pre,Stack.move tail rfl Supports.pop sites.live⟩
  | scalar =>
    obtain ⟨g,n,rep,⟨⟨pre,_⟩,_,tail⟩,eq⟩ := post
    exact ⟨g,n,rep,⟨pre,Stack.move tail rfl Supports.pop sites.live⟩,eq⟩

theorem Statement.inScope (h : Domain M Γ ρ R s names P) (live : Live ρ t)
    (space : Span M names s (declared s v steps))
    (name : v.name = s!"v{s.locals.size}") (pre : HoldsState env M Γ ρ P st start)
    (lo : M.base ≤ p.b) (bound : start.act.locals v.name = some p.b)
    {x : t.denoteIn env} (cell : Contents env Γ M.world start.mem t x p n)
    (addr : LocalAddress M v p e)
    {a : (Source env).Stm (.local t ρ) u} {b : Stm (.local t ρ) u}
    (body : Statement (R.bind (current env ρ t) ⟨pure e⟩) a b)
    (next : b.run (declared s v steps) = .ok ((),last)) (area : Span M names (declared s v steps) last)
    (res : Output u) (tail : List Stmt) (k : Cont) (stk : List Frame) :
    Runs M.world (a (x,st) >>= fun y => .ok (outerResult env ρ t u y))
      (fun y => completion (env := env) (ρ := ρ) (HoldsState env M Γ ρ P) u y (.seq tail k) stk)
      (start.atStmt .null (.seq (emitted (declared s v steps) last ++ tail) k) stk) := by
  have inner := h.opened live space name pre.1 lo bound (cell.target (f := start) M.lp) addr
  have state : HoldsState env M (Γ.push (.local t ρ) p) (.local t ρ) (Opened P v p) (x,st) start :=
    ⟨⟨pre.1,bound⟩,⟨p,n,by simp [Atlas.push],cell.move rfl (.inl h.sites.pushes)⟩,
      pre.2.move rfl (h.sites.pushes ρ) h.sites.live⟩
  exact (body inner next area res _ _ state tail k stk).bind
    fun _ _ result => Runs.ok (completion.pop h.sites res result)

end LeanGen.VerifiedCCde.Preservation
