import LeanGen.VerifiedCCde.Preservation.Reference

/-! Loop control cells are separate from every source object. Releasing the body scope preserves the increment and the saved upper bound. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)
open VerifiedCC.Spike (AByte)

structure LoopCells (M : Session) (s d : Context) (i stop : LocalVar) (ib sb : Nat) : Prop where
  left : InRange s.locals.size d.locals.size i.name
  right : InRange s.locals.size d.locals.size stop.name
  cursor : M.base ≤ ib
  limit : M.base ≤ sb

variable {env : Dim.Env} {M : Session} {Γ : Atlas} {ρ : Region} {t : Ty}
    {R : Relation env} {s d last : Context} {names : List String} {P : Assertion}
    {i stop : LocalVar} {ib sb j hi : Nat} {f g : Store}
    {st : ρ.denoteIn env} {w : World} {n al : Nat} {x : Int}

theorem Domain.later (h : Domain M Γ ρ R s names P) (pre : P f)
    (id : InRange s.locals.size d.locals.size i.name) (lo : M.base ≤ ib)
    (bound : f.act.locals i.name = some ib) : ¬Protected M.base s.locals.size f ib := by
  obtain ⟨_,le,_,eq⟩ := id
  exact (h.workspace.working f pre).act.fresh lo le (eq ▸ bound)

theorem Domain.writeFresh (h : Domain M Γ ρ R s names P)
    (pre : HoldsState env M Γ ρ P st f) (lo : M.base ≤ ib)
    (fresh : ¬Protected M.base s.locals.size f ib) (width : Nat) (y : Int) :
    HoldsState env M Γ ρ P st (f.write ib width y) := by
  have eq : f.write ib width y = f.replace ib ((bytesOfInt width y).map AByte.int) :=
    congrArg (fun m => {f with mem := m}) Store.write_mem
  rw [eq]
  exact ⟨h.change pre.1 lo fresh _, h.keep pre (Keeps.replace fresh)⟩

theorem Holds.other (h : Holds w f i ib n al x) {b : Nat} (ne : ib ≠ b)
    (off : Nat) (bs : List AByte) :
    Holds w {f with mem := writeBytes f.mem b off bs} i ib n al x := by
  have val : cellVal (writeBytes f.mem b off bs) ib n false al = some x := by
    unfold cellVal
    rw [write_other ne]
    exact h.contents
  exact ⟨⟨h.bound,h.declared,h.kind,h.plain,h.access,cellAt_of_cellVal val⟩,val⟩

theorem LoopCells.keep (h : LoopCells M s d i stop ib sb)
    (inv : Counters M.world f i stop ib sb j hi)
    (same : Keeps M.base d.locals.size f g) : Counters M.world g i stop ib sb j hi :=
  ⟨inv.separate,same.cell h.left.prior inv.cursor,same.cell h.right.prior inv.limit,
    inv.indexTy,inv.stopTy,inv.fits,inv.bounded⟩

abbrev counting (M : Session) (P : Assertion) (i stop : LocalVar) (ib sb j hi : Nat) : Assertion :=
  fun f => P f ∧ Counters M.world f i stop ib sb j hi

theorem Domain.counting (h : Domain M Γ ρ R s names P)
    (grow : Growth s d) (cells : LoopCells M s d i stop ib sb) :
    Domain M Γ ρ R d names (Preservation.counting M P i stop ib sb j hi) := by
  apply (h.advance grow).enrich _ (fun _ _ _ counter keep => cells.keep counter keep)
  intro f pre counter r p found off bs
  have prot := h.roots f pre found
  have left := h.later (i := i) (d := d) pre cells.left cells.cursor counter.cursor.bound
  have right := h.later (i := stop) (d := d) pre cells.right cells.limit counter.limit.bound
  exact ⟨counter.separate,counter.cursor.other (by rintro rfl; exact left prot) off bs,
    counter.limit.other (by rintro rfl; exact right prot) off bs,counter.indexTy,counter.stopTy,
    counter.fits,counter.bounded⟩

theorem Statement.iteration (dom : Domain M Γ ρ R s names P) (grow : Growth s d)
    (cells : LoopCells M s d i stop ib sb) (lt : j < hi) (arg : t.denoteIn env)
    (size : ∀ f, SizeValue M.world f (read (varExpr i)) j →
      MeaningOf env Γ M.world t f (read (varExpr i)) arg)
    {a : (Source env).Stm ρ .unit} {b : Stm ρ .unit}
    (deriv : Derives (R.bind (σ := ρ) (t := t) (fun _ => .ok arg) ⟨pure (read (varExpr i))⟩)
      (.stm ρ .unit) a b)
    (body : Statement (R.bind (σ := ρ) (t := t) (fun _ => .ok arg) ⟨pure (read (varExpr i))⟩) a b)
    (built : b.run (inner d) = .ok ((),last)) (area : Span M names d (restored d last)) :
    Command M.world (fun st f => HoldsState env M Γ ρ P st f ∧ Counters M.world f i stop ib sb j hi)
      (withIncrement last.block (varExpr i)).stmt a
      (resume (updated fun st f => HoldsState env M Γ ρ P st f ∧
        Counters M.world f i stop ib sb (j+1) hi)) := by
  let J := counting M P i stop ib sb j hi
  have bound := (dom.counting (j := j) (hi := hi) grow cells).bind (r := ρ) (t := t) arg
    (read (varExpr i)) (fun _ pre g keep => size g (cells.keep pre.2 keep).index)
  have gen : Growth (inner d) last := static deriv bound.fixed built
  let I := innerState env M Γ ρ J last
  refine Command.iteration lt I I ?_ ?_ (fun _ _ _ pre => pre.1.1.2) ?_
  · intro st f pre cnt
    exact bound.enter gen area ⟨⟨pre.1,cnt⟩,pre.2⟩
  · intro ids
    have result := body (bound.withScope last ids).captured built area.nested .unit
    rw [show emitted (inner d) last = last.block.statements.toList by simp [emitted,inner]] at result
    exact result
  · rintro ids st f ⟨⟨⟨pre,cnt⟩,occ⟩,stack⟩
    have act := (dom.workspace.working f pre).act
    have left := occ.separate act cnt.cursor.bound (fun mem =>
      (gen.captured.fresh _ mem).excludes cells.left.prior)
    have right := occ.separate act cnt.limit.bound (fun mem =>
      (gen.captured.fresh _ mem).excludes cells.right.prior)
    have fresh := dom.later (i := i) (d := d) pre cells.left cells.cursor cnt.cursor.bound
    have after := dom.writeFresh (st := st) ⟨pre,stack⟩ cells.cursor fresh 8 (j+1 : Nat)
    refine ⟨left,right,(dom.advance grow).leave gen area ⟨⟨after.1,?_⟩,after.2⟩⟩
    have eq : f.write ib 8 (j+1 : Nat) =
        f.replace ib ((bytesOfInt 8 (j+1 : Nat)).map AByte.int) :=
      congrArg (fun m => {f with mem := m}) Store.write_mem
    rw [eq]
    exact occ.retain (fun _ _ _ slot => slot.change ..)

end LeanGen.VerifiedCCde.Preservation
