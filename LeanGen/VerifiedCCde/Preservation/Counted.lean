import LeanGen.VerifiedCCde.Preservation.While
import LeanGen.VerifiedCCde.Preservation.Assignment
import LeanGen.VerifiedCCde.Preservation.Binary

/-! Half-open loops use a private unsigned cursor and a snapshot of the upper bound.
The increment is evaluated only when the cursor is strictly below that bound. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

variable {w : World} {σ : Type} {P : Invariant σ} {p : Expr} {code : Stmt}
    {body : Nat → Action σ} {lo hi : Nat}

theorem Command.counted (I : Nat → Invariant σ)
    (guard : ∀ i, lo ≤ i → ∀ s f, I i s f → Evaluates w f p (flagValue (decide (i < hi))))
    (exit : ∀ i, lo ≤ i → hi ≤ i → ∀ s f, I i s f → P s f)
    (step : ∀ i, lo ≤ i → i < hi →
      Command w (I i) code (body i) (resume (updated (I (i + 1))))) :
    Command w (I lo) (.while p code) (Semantics.loop body lo (hi - lo)) (resume (updated P)) := by
  intro s f pre k stk
  refine counted_runs (fun i t => atStatement (I i) t (.while p code) k stk)
    ?_ ?_ ⟨f, rfl, pre⟩
  · rintro i lower upper t _ ⟨d, rfl, hd⟩
    change Runs w (.ok ((), t)) (fun x => resume (updated P) x k stk) _
    apply (guard i lower t d hd).whileTest
    simp only [decide_eq_true_eq, Nat.not_lt_of_le upper, ↓reduceIte]
    exact Runs.ok ⟨d, rfl, exit i lower upper t d hd⟩
  · rintro i lower upper t _ ⟨d, rfl, hd⟩
    apply (guard i lower t d hd).whileTest
    simp only [decide_eq_true_eq, upper, ↓reduceIte]
    apply Runs.after (step i lower upper t d hd (.loopWhile p code k) stk)
    rintro y _ ⟨e, rfl, he⟩
    exact Reaches.of_exec (only_nullWhile.exec (.done ⟨e, rfl, he⟩))

/-- The non-effectful portion of a size expression, after its prelude. -/
structure SizeValue (w : World) (f : Store) (a : Expr) (x : Nat) : Prop where
  type : a.ty = word
  val : Computes w f a x
  fits : x < 2 ^ 64

variable {f : Store} {a b : Expr} {x y : Nat}

theorem SizeValue.literal (h : x < 2 ^ 64) : SizeValue w f (VerifiedCCde.literal x) x := by
  refine ⟨rfl, ?_, h⟩
  apply Settles.pure
  unfold VerifiedCCde.literal value
  rw [pureVal]

theorem SizeValue.widen (h : SizeValue w f a x) : Computes w f (cast word a) x := by
  unfold cast; rw [h.type]; exact h.val

theorem SizeValue.cmpOp (l : SizeValue w f a x) (r : SizeValue w f b y) (op : CmpOp) :
    Computes w f (cmp op a b) (flagValue (cmpNum op x y)) := by
  exact Settles.comparison (k := .unsigned 64) (i := .ulong) op rfl
    (by unfold cast; rw [l.type]; exact (show a.ty.ty = .int .ulong by rw [l.type]; rfl))
    l.widen r.widen

theorem SizeValue.lt (l : SizeValue w f a x) (r : SizeValue w f b y) :
    Evaluates w f (cmp .lt a b) (flagValue (decide (x < y))) := by
  have cmp := l.cmpOp r .lt
  simp only [cmpNum, Int.ofNat_lt] at cmp
  exact cmp.evaluates

theorem SizeValue.arithmetic (l : SizeValue w f a x) (r : SizeValue w f b y)
    (op : ArithOp) {z : Nat} (fits : z < 2 ^ 64) (eq : intArith op false 64 x y = some z) :
    SizeValue w f (arith op a b) z :=
  ⟨rfl, Settles.arithmetic (k := .unsigned 64) rfl l.widen r.widen eq, fits⟩

theorem SizeValue.succ (l : SizeValue w f a x) (r : SizeValue w f b y) (le : x < y) :
    SizeValue w f (arith .add a (VerifiedCCde.literal 1)) (x + 1) := by
  have fits := r.fits
  refine l.arithmetic (.literal (by decide)) .add (by omega) ?_
  rw [intArith_add_unsigned, Int.emod_eq_of_lt (by omega) (by omega)]
  simp

/-- The two slots are private to the loop. The Cde body sees only a value for the index. -/
structure Counters (w : World) (f : Store) (i stop : LocalVar) (ib sb x hi : Nat) : Prop where
  separate : sb ≠ ib
  cursor : Holds w f i ib 8 8 x
  limit : Holds w f stop sb 8 8 hi
  indexTy : i.type = word
  stopTy : stop.type = word
  fits : x < 2 ^ 64
  bounded : hi < 2 ^ 64

variable {i stop : LocalVar} {ib sb : Nat}

theorem Counters.index (h : Counters w f i stop ib sb x hi) :
    SizeValue w f (read (varExpr i)) x :=
  ⟨h.indexTy, .pure h.cursor.read, h.fits⟩

theorem Counters.bound (h : Counters w f i stop ib sb x hi) :
    SizeValue w f (read (varExpr stop)) hi :=
  ⟨h.stopTy, .pure h.limit.read, h.bounded⟩

theorem Counters.next (h : Counters w f i stop ib sb x hi) (lt : x < hi) :
    Counters w (f.write ib 8 (x + 1 : Nat)) i stop ib sb (x + 1) hi := by
  have fits := (h.index.succ h.bound lt).fits
  have cell := h.cursor.written (x + 1 : Nat)
  rw [wrap_unsigned (n := 8) fits] at cell
  exact ⟨h.separate, cell, h.limit.frame h.separate, h.indexTy, h.stopTy, fits, h.bounded⟩

def increment (i : Expr) := assign i (arith .add (read i) (literal 1))

theorem Segment.incrementCursor {R : Invariant σ} (lt : x < hi)
    (counter : ∀ s f, P s f → Counters w f i stop ib sb x hi)
    (frame : ∀ s f, P s f → R s (f.write ib 8 (x + 1 : Nat))) :
    Segment w P [increment (varExpr i)] (fun s => .ok ((), s))
      (resume (updated fun s f => R s f ∧ Counters w f i stop ib sb (x + 1) hi)) := by
  apply Command.singleton
  intro s d hd k stk
  have h := counter s d hd
  have step := h.index.succ h.bound lt
  exact h.cursor.storeComputed step.val step.fits
    (Runs.ok ⟨_, rfl, frame s d hd, h.next lt⟩)

/-- The generated comparison reads both stored endpoints on every iteration.
Each body invocation includes the cursor update in the same lexical block. -/
theorem Command.countedBlock (I : Nat → Invariant σ) (b : Block)
    (step : ∀ x, lo ≤ x → x < hi →
      Command w (fun s f => I x s f ∧ Counters w f i stop ib sb x hi)
        b.stmt (body x)
        (resume (updated fun s f => I (x + 1) s f ∧ Counters w f i stop ib sb (x + 1) hi)))
    (exit : ∀ x, lo ≤ x → hi ≤ x → ∀ s f,
      I x s f → Counters w f i stop ib sb x hi → P s f) :
    Command w (fun s f => I lo s f ∧ Counters w f i stop ib sb lo hi)
      (.while (cmp .lt (read (varExpr i)) (read (varExpr stop))) b.stmt)
      (Semantics.loop body lo (hi - lo)) (resume (updated P)) := by
  apply Command.counted (fun x s f => I x s f ∧ Counters w f i stop ib sb x hi)
  · exact fun _ _ _ _ h => h.2.index.lt h.2.bound
  · exact fun x lower upper s f h => exit x lower upper s f h.1 h.2
  · exact step

end LeanGen.VerifiedCCde.Preservation
