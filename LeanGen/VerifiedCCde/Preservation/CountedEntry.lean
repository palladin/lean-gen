import LeanGen.VerifiedCCde.Preservation.CheckedSize
import LeanGen.VerifiedCCde.Preservation.Allocation

/-! Initialize the two hidden loop slots in builder order. The upper
endpoint may emit a prelude, but cannot overwrite the saved lower endpoint. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Semantics (Fault)
variable {α β σ : Type} {w : World} {base : Nat} {s t : Context}
    {P R : Invariant σ} {i stop : LocalVar} {ib sb : Nat} {a b : Expr}

def emitted (s t : Context) :=
  t.block.statements.toList.drop s.block.statements.size

theorem Appends.emitted {code : List Stmt} (app : Appends s t code) :
    Preservation.emitted s t = code := by
  unfold Preservation.emitted
  rw [app]
  simp

theorem Evaluation.appended {I : Assertion} {x : Except Fault α} {V : Meaning α}
    (h : Evaluation w base I s t x V) : Appends s t (emitted s t) := by
  obtain ⟨_, code, app, _⟩ := h
  rw [app.emitted]
  exact app

theorem Evaluation.thenRun {I : Assertion} {x : Except Fault α} {V : Meaning α}
    {g : α → Except Fault β} {Q : β → Config → Prop} {f : Store} {tail : List Stmt}
    {k : Cont} {stk : List Frame}
    (h : Evaluation w base I s t x V) (pre : I f)
    (step : ∀ a d, x = .ok a → I d → Keeps base s.locals.size f d → V d a →
      Runs w (g a) Q (d.atStmt .null (.seq tail k) stk)) :
    Runs w (x >>= g) Q (f.atStmt .null (.seq (emitted s t ++ tail) k) stk) := by
  obtain ⟨_, code, app, run⟩ := h
  rw [app.emitted]
  have work := run f pre tail k stk
  cases x with
  | error err => cases err <;> exact work
  | ok a =>
    refine Reaches.thenRuns work ?_
    rintro _ ⟨d,rfl,inv,keep,val⟩
    exact step a d rfl inv keep val.now

def loopStmt (i stop : LocalVar) (body : Block) :=
  Stmt.while (cmp .lt (read (varExpr i)) (read (varExpr stop))) body.stmt

def runCounted (lo hi : σ → Except Fault Nat) (body : Nat → Action σ) : Action σ := fun st => do
  let l ← lo st
  let h ← hi st
  Semantics.loop body l (h - l) st

def initSlot (v : LocalVar) (e : Expr) := Stmt.init v.name #[.store #[] e]

structure PrivateCounters (w : World) (P : Invariant σ) (i stop : LocalVar) (ib sb : Nat) : Prop where
  separate : sb ≠ ib
  iType : i.type = word
  stopType : stop.type = word
  cursor : ∀ st f, P st f → Slot w f i ib 8 8
  limit : ∀ st f, P st f → Slot w f stop sb 8 8
  updateI : ∀ st f, P st f → ∀ x : Nat, x < 2 ^ 64 → P st (f.write ib 8 x)
  updateStop : ∀ st f, P st f → ∀ x : Nat, x < 2 ^ 64 → P st (f.write sb 8 x)

theorem Slot.writeSize {v : LocalVar} {f : Store} {x : Nat}
    (slot : Slot w f v ib 8 8) (fits : x < 2 ^ 64) :
    Holds w (f.write ib 8 x) v ib 8 8 x := by
  have wrote := slot.written x
  rw [wrap_unsigned (n := 8) fits] at wrote
  exact wrote

theorem Segment.counted {u v : Context} {lo hi : σ → Except Fault Nat} {body : Nat → Action σ}
    {block : Block} (early : PriorName u.locals.size i.name)
    (slots : PrivateCounters w P i stop ib sb)
    (lower : ∀ st, Evaluation w base (P st) s t (lo st) (sizesAt w a))
    (upper : ∀ st, Evaluation w base (P st) u v (hi st) (sizesAt w b))
    (loop : ∀ l h, (∃ st, lo st = .ok l ∧ hi st = .ok h) →
      Command w (fun st f => P st f ∧ Counters w f i stop ib sb l h)
      (loopStmt i stop block) (Semantics.loop body l (h-l)) (resume (updated R))) :
    Segment w P (emitted s t ++ [initSlot i a] ++ emitted u v ++
      [initSlot stop b, loopStmt i stop block]) (runCounted lo hi body) (resume (updated R)) := by
  intro st f pre tail k stk
  simp only [List.append_assoc, List.cons_append, List.nil_append, runCounted]
  refine (lower st).thenRun pre ?_
  intro l d lowerEq inv _ lv
  have slot := slots.cursor st d inv
  apply Runs.of_exec
  refine exec_nullSeq (.done (slot.initComputed lv.val ?_))
  refine (upper st).thenRun (slots.updateI st d inv l lv.fits) ?_
  intro h g upperEq post keep hv
  have saved := keep.cell early (slot.writeSize lv.fits)
  have last := slots.limit st g post
  apply Runs.of_exec
  refine exec_nullSeq (.done (last.initComputed hv.val ?_))
  apply Runs.of_exec
  exact exec_nullSeq (.done (loop l h ⟨st,lowerEq,upperEq⟩ st _
    ⟨slots.updateStop st g post h hv.fits, slots.separate, saved.frame (Ne.symm slots.separate),
      last.writeSize hv.fits, slots.iType, slots.stopType, lv.fits, hv.fits⟩ _ _))

theorem Holds.releaseOther {f : Store} {n al : Nat} {x : Int} {bs : List Nat}
    (h : Holds w f i ib n al x) (old : ib ∉ bs) :
    Holds w (f.release bs) i ib n al x := by
  refine ⟨h.toSlot.releaseOther old, ?_⟩
  unfold Store.release cellVal
  rw [freeAll_other old]
  exact h.contents

theorem Counters.release {f : Store} {x hi : Nat} {bs : List Nat}
    (h : Counters w f i stop ib sb x hi) (left : ib ∉ bs) (right : sb ∉ bs) :
    Counters w (f.release bs) i stop ib sb x hi :=
  ⟨h.separate, h.cursor.releaseOther left, h.limit.releaseOther right,
    h.indexTy, h.stopTy, h.fits, h.bounded⟩

theorem Command.iteration {x hi : Nat} {body : Action σ} {block : Block} (lt : x < hi)
    (I J : List Nat → Invariant σ)
    (enter : ∀ st f, P st f → Counters w f i stop ib sb x hi → ∃ a m bs,
      AllocLocals w.program f.act f.mem block.names.toList a m bs ∧ I bs st ⟨a,m,f.log⟩)
    (step : ∀ bs, Segment w (I bs) block.statements.toList body (resume (updated (J bs))))
    (counter : ∀ bs st f, J bs st f → Counters w f i stop ib sb x hi)
    (leave : ∀ bs st f, J bs st f → ib ∉ bs ∧ sb ∉ bs ∧
      R st ((f.write ib 8 (x+1 : Nat)).release bs)) :
    Command w (fun st f => P st f ∧ Counters w f i stop ib sb x hi)
      (withIncrement block (varExpr i)).stmt body
      (resume (updated fun st f => R st f ∧ Counters w f i stop ib sb (x+1) hi)) := by
  refine Command.block I (fun st f h => enter st f h.1 h.2) ?_
  intro bs
  simp only [withIncrement, Array.toList_push]
  intro st f pre tail k stk
  rw [List.append_assoc]
  refine (step bs st f pre _ k stk).after ?_
  rintro ⟨_,s⟩ _ ⟨g,rfl,post⟩
  obtain ⟨left,right,inv⟩ := leave bs s g post
  have counters := counter bs s g post
  have add := counters.index.succ counters.bound lt
  change Runs w (.ok ((),s)) (fun pair => resume
    (fun p : Unit × σ => fun f => R p.2 (f.release bs) ∧
      Counters w (f.release bs) i stop ib sb (x+1) hi) pair (.seq tail k) stk) _
  apply Runs.of_exec
  exact exec_nullSeq (.done (counters.cursor.storeComputed add.val add.fits
    (Runs.ok ⟨_,rfl,inv,(counters.next lt).release left right⟩)))

def finiteStep (n : Nat) (body : Fin n → Action σ) (j : Nat) : Action σ := fun st =>
  if lt : j < n then body ⟨j,lt⟩ st else .error .outOfBounds

def finiteCode (i stop : LocalVar) (bound : Expr) (block : Block) : List Stmt :=
  [initSlot i (literal 0), initSlot stop bound, loopStmt i stop (withIncrement block (varExpr i))]

theorem Segment.forFin {n : Nat} {body : Fin n → Action σ} {block : Block}
    (slots : PrivateCounters w P i stop ib sb)
    (bound : ∀ st f, P st f → SizeValue w f b n)
    (step : ∀ j : Fin n, Command w (fun st f => P st f ∧ Counters w f i stop ib sb j.val n)
      (withIncrement block (varExpr i)).stmt (body j)
      (resume (updated fun st f => P st f ∧ Counters w f i stop ib sb (j.val+1) n))) :
    Segment w P (finiteCode i stop b block) (Semantics.loop (finiteStep n body) 0 n)
      (resume (updated P)) := by
  intro st f pre tail k stk
  have cursor := slots.cursor st f pre
  have pre' := slots.updateI st f pre 0 (by decide)
  have last := slots.limit st _ pre'
  have limit := bound st _ pre'
  have steps : ∀ x, 0 ≤ x → x < n →
      Command w (fun st f => P st f ∧ Counters w f i stop ib sb x n)
        (withIncrement block (varExpr i)).stmt (finiteStep n body x)
        (resume (updated fun st f => P st f ∧ Counters w f i stop ib sb (x+1) n)) := by
    intro x _ lt
    rw [show finiteStep n body x = body ⟨x, lt⟩ from funext fun _ => dite_eq_left lt]
    exact step ⟨x, lt⟩
  have loop := Command.countedBlock (P := P) (fun _ => P) _ steps
    (fun _ _ _ _ _ p _ => p)
  apply Runs.of_exec
  refine exec_nullSeq (.done (cursor.initComputed (SizeValue.literal (x := 0) (by decide)).val ?_))
  apply Runs.of_exec
  refine exec_nullSeq (.done (last.initComputed limit.val ?_))
  apply Runs.of_exec
  exact exec_nullSeq (.done (loop st _
    ⟨slots.updateStop st _ pre' n limit.fits, slots.separate,
      (cursor.writeSize (x := 0) (by decide)).frame (Ne.symm slots.separate),
      last.writeSize limit.fits, slots.iType, slots.stopType, by decide, limit.fits⟩ _ _))

end LeanGen.VerifiedCCde.Preservation
