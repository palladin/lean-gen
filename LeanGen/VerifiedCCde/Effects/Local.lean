import LeanGen.VerifiedCCde.Effects.Control

/-! Local values and aggregates can carry a reply across later requests.
Only lexical state is popped at scope exit. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Effects
open LeanGen.Effects Preservation LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic
open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)

variable {E : Family} {S H : Type} {host : Host E H} {rel : S → H → Prop}
    {env : Dim.Env} {R : Relation env} {ρ : Region} {t u : Ty}
open Cde (ByValue Live)
open Storage

private theorem Valid.in_scope {M : Session} {Γ : Atlas} {s last : Context}
    {names : List String} {P : Assertion} {v : LocalVar} {steps : Array InitStep}
    {start : Store} {p : Place} {e : Expr} {n : Nat} {st : ρ.denoteIn env}
    (h : Domain M Γ ρ R s names P) (live : Live ρ t)
    (space : Span M names s (declared s v steps))
    (name : v.name = s!"v{s.locals.size}") (pre : HoldsState env M Γ ρ P st start)
    (lo : M.base ≤ p.b) (bound : start.act.locals v.name = some p.b)
    {x : t.denoteIn env} (cell : Contents env Γ M.world start.mem t x p n)
    (addr : LocalAddress M v p e)
    {a : LeanGen.Effects.Stmt E S env (.local t ρ) u} {b : Stm (.local t ρ) u}
    (body : Valid host rel (R.bind (current env ρ t) ⟨pure e⟩) a b)
    (next : b.run (declared s v steps) = .ok ((),last)) (area : Span M names (declared s v steps) last)
    (res : Output u) (svc : Services M.world M.base M.root M.final host)
    {state : S} {i : H} (related : rel state i) (tail : List LeanCFrontend.Ast.Stmt) (k : Cont) (stk : List Frame) :
    Checks M.world host i (a ((x,st),state) >>= fun y => pure (y.1,y.2.1.2,y.2.2))
      (fun y j cfg => rel y.2.2 j ∧ completion (env := env) (ρ := ρ)
        (HoldsState env M Γ ρ P) u (y.1,y.2.1) (.seq tail k) stk cfg)
      (start.atStmt .null (.seq (emitted (declared s v steps) last ++ tail) k) stk) := by
  have inner := h.opened live space name pre.1 lo bound (cell.target (f := start) M.lp) addr
  have state : HoldsState env M (Γ.push (.local t ρ) p) (.local t ρ) (Opened P v p) (x,st) start :=
    ⟨⟨pre.1,bound⟩,⟨p,n,by simp [Atlas.push],cell.move rfl (.inl h.sites.pushes)⟩,
      pre.2.move rfl (h.sites.pushes ρ) h.sites.live⟩
  refine Checks.bind (f := fun y => pure (y.1,y.2.1.2,y.2.2))
    (body.runs svc inner next area res _ _ _ related _ state tail k stk) ?_
  exact fun _ _ _ result => Checks.ok ⟨result.1,completion.pop h.sites res result.2⟩

theorem Valid.newRef [plain : ByValue t] [live : Live ρ t] [Live ρ u] {a b}
    {f : (Source env).Exp (.local t ρ) (FreshPtr ρ t) → LeanGen.Effects.Stmt E S env (.local t ρ) u}
    {g : Exp (.local t ρ) (FreshPtr ρ t) → Stm (.local t ρ) u}
    (arg : Derives R (.exp ρ t) a b)
    (ih : ∀ {x y}, Valid host rel (R.bind x y) (f x) (g y)) :
    Valid host rel R ((evaluator E S env).newRef a f) (backend.newRef b g) := by
  constructor
  · intro fixed
    exact Builds.bind (static arg fixed) fun _ => (Builds.declare ..).bind fun e =>
      ih.growth (fixed.bind (current env ρ t) (address e))
  intro M Γ s last names P svc dom code space res
  change (do
    let x ← b.run
    let v ← declare x.ty #[.store #[] x] true
    (g ⟨pure (address v)⟩).run : Build Unit) s = _ at code
  obtain ⟨e,d,first,tail⟩ := bind_ok code
  obtain ⟨y,o,make,next⟩ := bind_ok tail
  obtain ⟨n,align,rfl,rfl⟩ := declare_ok make
  let v := localVar d e.ty n true
  let j := initialized d v e
  have before : Growth s d := static arg dom.fixed first
  have init : Growth d j := Growth.declare rfl _
  have after : Growth j last :=
    ih.growth (dom.fixed.bind (current env ρ t) (address (varExpr v))) next
  have area := (space.right before).left after
  obtain ⟨mem,decl,_⟩ := area.fresh rfl
  have here := dom.advance before
  intro st state i related initial pre tail k stk
  have val := dom.expression arg first ((space.left after).left init) st
  rw [(val.appended.trans ((Appends.init d v #[.store #[] e]).trans after.appended)).emitted,
    List.append_assoc,List.append_assoc,List.singleton_append]
  refine Evaluation.before (g := fun x => f (current env ρ t) ((x,st),state) >>= fun y =>
    pure (y.1,y.2.1.2,y.2.2)) val pre ?_
  intro x h _ entry _ value
  obtain ⟨z,c,al,bytes,img,data,enc,ev⟩ := image_of_value M.lp plain value
  obtain ⟨id,active⟩ := here.workspace.slots h entry.1 _ mem
  have slot := active.value M.lp (PlainLocal.of_alignment (t := d) img.basic align)
    ((here.workspace.working h entry.1).declared decl)
  have fresh := here.fresh entry.1 (v := v) rfl active.1 slot.bound
  have post : HoldsState env M Γ ρ P st (h.replace id bytes) :=
    ⟨here.change entry.1 active.1 fresh bytes,here.keep entry (Keeps.replace fresh)⟩
  have cell : Contents env Γ M.world (h.replace id bytes).mem t x ⟨id,0,v.type⟩ c.size :=
    .atom img data ((slot.cell data).written enc)
  apply Checks.of_exec
  refine exec_nullSeq (.done (Checks.pre (fun _ => slot.initialise data enc ev) ?_))
  exact Valid.in_scope (p := ⟨id,0,v.type⟩) (u := u) here live area rfl post active.1 slot.bound cell
    (LocalAddress.variable data.plain) ih next ((space.right before).right init) res svc related tail k stk

theorem Valid.newStorage [Cde.IsBase t] [live : Live ρ t] [Live ρ u] {a b}
    {f : (Source env).Exp (.local t ρ) (FreshPtr ρ t) → LeanGen.Effects.Stmt E S env (.local t ρ) u}
    {g : Exp (.local t ρ) (FreshPtr ρ t) → Stm (.local t ρ) u}
    (arg : Derives R (.init ρ t) a b)
    (ih : ∀ {x y}, Valid host rel (R.bind x y) (f x) (g y)) :
    Valid host rel R ((evaluator E S env).newStorage a f) (backend.newStorage b g) := by
  constructor
  · intro fixed
    exact Builds.bind (Builds.bind (static arg fixed) fun obj => (Builds.finish obj).bind fun _ =>
      (Builds.declare ..).bind fun _ => .pure _) fun e =>
      ih.growth (fixed.bind (current env ρ t) e)
  intro M Γ s last names P svc dom code space res
  change (do let p ← storage b; (g ⟨pure p⟩).run : Build Unit) s = _ at code
  obtain ⟨y,o,make,next⟩ := bind_ok code
  obtain ⟨obj,d,n,first,align,rfl,rfl⟩ := storage_ok make
  let v := localVar d obj.ty n true
  let ops := (steps 0 obj.stores).toArray
  let j := declared d v ops
  have before := object_shape arg dom.fixed first
  have init : Growth d j := Growth.declare rfl _
  have after : Growth j last :=
    ih.growth (dom.fixed.bind (current env ρ t) (objectAddress (varExpr v))) next
  have area := (space.right before).left after
  obtain ⟨mem,decl,_⟩ := area.fresh rfl
  have here := dom.advance before
  intro st state i related initial pre tail k stk
  have start : Initial R a b := statements arg
  have val := start.finish dom first ((space.left after).left init) (Nat.le_refl _) st
  rw [(val.appended.trans ((Appends.init d v ops).trans after.appended)).emitted,
    List.append_assoc,List.append_assoc,List.singleton_append]
  refine Evaluation.before (g := fun x => f (current env ρ t) ((x,st),state) >>= fun y =>
    pure (y.1,y.2.1.2,y.2.2)) val pre ?_
  intro x h _ entry _ value
  obtain ⟨id,active⟩ := here.workspace.slots h entry.1 _ mem
  have work := here.workspace.working h entry.1
  have slot := active.resident (work.declared decl)
  have fresh := here.fresh entry.1 (v := v) rfl active.1 slot.bound
  apply Checks.of_exec
  refine exec_nullSeq (.done (Checks.of_reaches ?_))
  refine value.initialise (out := .ok ()) (post := fun _ => _) slot align
    (by rw [← dom.unit]; exact area.layouts)
    (by rw [work.future.unit]; exact dom.unit) dom.unit work.act fresh ?_
  intro dest wrote leaf size cell addr
  have bound : dest.act.locals v.name = some id := by rw [wrote.act]; exact slot.bound
  apply Runs.ok
  exact Valid.in_scope (p := ⟨id,0,leaf⟩) (u := u) here live area rfl
    (wrote.post here active.1 fresh entry) active.1 bound cell addr ih next
    ((space.right before).right init) res svc related tail k stk

end LeanGen.VerifiedCCde.Effects
