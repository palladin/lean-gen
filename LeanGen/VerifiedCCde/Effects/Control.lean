import LeanGen.VerifiedCCde.Effects.Statement

/-! Binding and branching between requests. A skipped branch has no events. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Effects
open LeanGen.Effects Preservation LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic
open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)

variable {E : Family} {S H : Type} {host : Host E H} {rel : S → H → Prop}
    {env : Dim.Env} {R : Relation env} {ρ : Region} {t u : Ty}

private theorem Checks.of_advance {w : World} {α : Type} {h : H} {a : Computation E α}
    {Q : α → H → Config → Prop} {c : Config}
    (pre : Advances w (Checks w host h a Q) c) : Checks w host h a Q c :=
  Checks.of_reaches
    (.step pre.1 (fun l d mv => (pre.2 l d mv).1)
      (fun l d mv => .done (pre.2 l d mv).2))

/-- Block allocation is a genuine silent transition. Proving this separately
lets loops count it, including loops with empty bodies. -/
private theorem advance_block {w : World} {f : Store} {b : VerifiedCCde.Block}
    {act : Act} {m : Mem} {ids : List Nat} {k : Cont} {stk : List Frame} {Q : Config → Prop}
    (alloc : AllocLocals w.program f.act f.mem b.names.toList act m ids)
    (next : Q (.stmt .null (.seq b.statements.toList (.endBlock ids k)) act stk m,f.log)) :
    Advances w Q (f.atStmt b.stmt k stk) := by
  refine ⟨⟨none,(.stmt .null (.seq b.statements.toList (.endBlock ids k)) act stk m,f.log),
    ⟨.block alloc,by simp [Store.atStmt]⟩,trivial⟩,?_⟩
  rintro l ⟨d,log⟩ ⟨⟨mv,history⟩,_⟩
  change Step _ _ f.log (.stmt (.block b.names b.statements) k f.act stk f.mem) l d at mv
  cases mv with
  | block other =>
    obtain ⟨rfl,rfl,rfl⟩ := allocLocals_det alloc other
    have eq : log = f.log := by simpa [Store.atStmt] using history
    subst log
    exact ⟨trivial,next⟩
  | blockUB _ missing => exact absurd ⟨_,_,_,alloc⟩ missing

theorem Valid.block {M : Session} {P : Assertion} {Γ : Atlas} {names : List String}
    {s d : Context} {a : LeanGen.Effects.Stmt E S env ρ .unit} {b : Stm ρ .unit}
    (valid : Valid host rel R a b) (svc : Services M.world M.base M.root M.final host)
    (dom : Domain M Γ ρ R s names P) (built : b.run (inner s) = .ok ((),d))
    (space : Span M names s (restored s d)) :
    ∀ st h i, rel h i → ∀ f, HoldsState env M Γ ρ P st f →
    ∀ k stk, Advances M.world (Checks M.world host i (a (st,h)) (fun y j cfg => rel y.2.2 j ∧
      atStatement (HoldsState env M Γ ρ P) y.2.1 .null k stk cfg)) (f.atStmt d.block.stmt k stk) := by
  intro st h i hi f pre k stk
  have grow := valid.growth dom.fixed built
  obtain ⟨act,mem,ids,alloc,entry⟩ := dom.enter grow space pre
  apply advance_block alloc
  have step := valid.runs svc (dom.withScope d ids).captured built space.nested .unit
    st h i hi _ entry [] (.endBlock ids k) stk
  rw [show emitted (inner s) d = d.block.statements.toList by simp [emitted,inner],List.append_nil] at step
  apply step.after
  rintro x j _ ⟨related,g,rfl,post⟩
  exact Reaches.of_exec (exec_nullSeqEnd (exec_nullEnd
    (.done ⟨related,g.release ids,rfl,dom.leave grow space post⟩)))

theorem Valid.branch {p a} {x y : LeanGen.Effects.Stmt E S env ρ .unit} {b c : Stm ρ .unit}
    (test : Derives R (.exp ρ .bool) p a)
    (l : Valid host rel R x b) (r : Valid host rel R y c) :
    Valid host rel R ((evaluator E S env).if_ p x y) (backend.if_ a b c) := by
  refine ⟨fun fixed => Builds.bind (static test fixed) fun _ =>
    Builds.branch _ (l.growth fixed) (r.growth fixed),?_⟩
  intro M Γ s u names P svc dom code space _
  change (do VerifiedCCde.branch (← a.run) b.run c.run : Build Unit) s = _ at code
  obtain ⟨pred,o,guard,rest⟩ := bind_ok code
  unfold VerifiedCCde.branch at rest
  obtain ⟨⟨⟨⟩,_⟩,_,first,rest⟩ := bind_ok rest
  obtain ⟨d,hd,rfl,rfl⟩ := capture_ok first
  obtain ⟨⟨⟨⟩,_⟩,_,second,out⟩ := bind_ok rest
  obtain ⟨m,hm,rfl,rfl⟩ := capture_ok second
  have front : Growth s o := static test dom.fixed guard
  have left : Growth (inner o) d := l.growth dom.fixed hd
  have right : Growth (inner (restored o d)) m := r.growth dom.fixed hm
  have last := (Extends.emit (s := restored (restored o d) m) out).growth
  have more := left.restore.trans right.restore
  have slots := (space.right front).left last
  have trueRun := l.block svc (dom.advance front) hd (slots.left right.restore)
  have falseRun := r.block svc ((dom.advance front).advance left.restore) hm (slots.right left.restore)
  have app : Appends o u [.ite pred d.block.stmt m.block.stmt] :=
    emit_ok (s := restored (restored o d) m) out
  intro st h i hi f pre tail cont stk
  have cond := dom.expression test guard (space.left (more.trans last)) st
  rw [(cond.appended.trans app).emitted,List.append_assoc]
  refine Evaluation.before (g := fun z => if z then x (st,h) else y (st,h)) cond pre ?_
  intro z g _ inv _ val
  apply Checks.of_exec
  refine exec_nullSeq (.done (Checks.pre (fun _ => (Flag.evaluates val).ite) ?_))
  cases z with
  | true => exact Checks.of_advance (trueRun st h i hi g inv _ _)
  | false => exact Checks.of_advance (falseRun st h i hi g inv _ _)

theorem Valid.letL [plain : Cde.ByValue t] {a b}
    {f : (Source env).Exp ρ t → LeanGen.Effects.Stmt E S env ρ u} {g : Exp ρ t → Stm ρ u}
    (arg : Derives R (.exp ρ t) a b)
    (ih : ∀ {x y}, Valid host rel (R.bind x y) (f x) (g y)) :
    Valid host rel R ((evaluator E S env).letL a f) (backend.letL b g) := by
  constructor
  · intro fixed
    exact Builds.bind (static arg fixed) fun _ => (Builds.snapshot _).bind fun e =>
      ih.growth (fixed.bind (fun _ => .error .outOfBounds) e)
  intro M Γ s last names P svc dom code space res
  change (do let y ← snapshot (← b.run); (g ⟨pure y⟩).run : Build Unit) s = _ at code
  obtain ⟨e,d,first,tail⟩ := bind_ok code
  obtain ⟨y,o,make,next⟩ := bind_ok tail
  obtain ⟨n,align,rfl,rfl⟩ := snapshot_ok make
  let v := localVar d e.ty n false
  let j := initialized d v e
  have before : Growth s d := static arg dom.fixed first
  have init : Growth d j := Growth.declare rfl _
  have after : Growth j last :=
    ih.growth (dom.fixed.bind (fun _ => .error .outOfBounds) (read (varExpr v))) next
  have area := (space.right before).left after
  obtain ⟨mem,decl,prior⟩ := area.fresh rfl
  have here := dom.advance before
  intro st h i hi start pre tail k stk
  have val := dom.expression arg first ((space.left after).left init) st
  rw [(val.appended.trans ((Appends.init d v #[.store #[] e]).trans after.appended)).emitted,
    List.append_assoc,List.append_assoc,List.singleton_append]
  refine Evaluation.before (g := fun x => f (fun _ => .ok x) (st,h)) val pre ?_
  intro x zf _ entry _ value
  obtain ⟨z,c,al,bytes,img,data,enc,ev⟩ := image_of_value M.lp plain value
  obtain ⟨id,active⟩ := here.workspace.slots zf entry.1 _ mem
  have slot := active.auto M.lp (PlainLocal.of_alignment img.basic align)
    ((here.workspace.working zf entry.1).declared decl)
  have fresh := here.fresh entry.1 (v := v) rfl active.1 slot.bound
  let J := fun h => P h ∧ Saved v id c al z h
  have saved : Domain M Γ ρ R j names J := here.snapshot rfl active.1 prior
  have bind := saved.bind (r := ρ) (t := t) x (read (varExpr v)) (by
    intro store ph dest keep
    have dcl := (saved.workspace.working store ph).declared decl
    have dcl' : dest.act.localVar v.name = some v := by
      unfold Act.localVar; rw [keep.body]; exact dcl
    exact (ph.2.keep (M := M) (s := j) prior keep).read (M := M) dcl' img data)
  have post : HoldsState env M Γ ρ J st (zf.replace id bytes) :=
    ⟨⟨here.change entry.1 active.1 fresh bytes,slot.bound,(slot.cell data).written enc⟩,
      here.keep entry (Keeps.replace fresh)⟩
  apply Checks.of_exec
  refine exec_nullSeq (.done (Checks.pre (fun _ => slot.initialise data enc ev) ?_))
  exact (ih.runs svc bind next ((space.right before).right init) res st h i hi _ post tail k stk).mono
    fun _ _ _ result => ⟨result.1,completion.weaken (env := env) (ρ := ρ) res
      (fun _ _ h => ⟨h.1.1,h.2⟩) result.2⟩

end LeanGen.VerifiedCCde.Effects
