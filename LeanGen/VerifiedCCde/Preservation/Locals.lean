import LeanGen.VerifiedCCde.Preservation.Inputs
import LeanGen.VerifiedCCde.Preservation.Assignment

/-! Local scalar bindings. The invariant keeps the block identifier separate
from the semantic value, so aliasing a location preserves the identity of the
C cell. Only the addressed cell changes on an assignment. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

def Contains (w : World) (f : Store) (v : LocalVar) (b : Nat) (k : Cde.Scalar)
    (x : k.denote) : Prop :=
  v.type = scalar k ∧ ∃ n, Represents k x n ∧ Holds w f v b (bytes k) (bytes k) n

def Stable {σ : Type} (P : Invariant σ) (b : Nat) : Prop :=
  ∀ s f, P s f → ∀ n z, P s (f.write b n z)

def extended {σ : Type} (w : World) (P : Invariant σ) (v : LocalVar) (b : Nat)
    (k : Cde.Scalar) : Invariant (k.denote × σ) :=
  fun s f => P s.2 f ∧ Contains w f v b k s.1

variable {σ α : Type} {w : World} {f : Store} {v : LocalVar} {b d : Nat} {k : Cde.Scalar}
    {x : k.denote} {P R : Invariant σ} {e : Expr}

theorem Contains.value (h : Contains w f v b k x) : ScalarValue w f (read (varExpr v)) k x := by
  obtain ⟨ty, n, ⟨lt, eq⟩, cell⟩ := h
  refine ⟨BitVec.ofNat k.width n, ⟨ty, ?_⟩, ?_⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]; exact .pure cell.read
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]; exact eq

theorem Contains.frame {n : Nat} {z : Int} (h : Contains w f v b k x) (ne : b ≠ d) :
    Contains w (f.write d n z) v b k x := by
  obtain ⟨ty, bits, rep, cell⟩ := h
  exact ⟨ty, bits, rep, cell.frame ne⟩

theorem Stable.extended (h : Stable P d) (ne : b ≠ d) :
    Stable (Preservation.extended w P v b k) d :=
  fun s f pre n z => ⟨h s.2 f pre.1 n z, pre.2.frame ne⟩

theorem Slot.writeScalar (h : Slot w f v b (bytes k) (bytes k)) (ty : v.type = scalar k)
    {n : Nat} (rep : Represents k x n) : Contains w (f.write b (bytes k) n) v b k x := by
  have fit : n < 2 ^ (8 * bytes k) := by
    rw [bytes_width]; exact rep.1
  have written := h.written n
  rw [wrap_unsigned fit] at written
  exact ⟨ty, n, rep, written⟩

theorem ScalarValue.raw (h : ScalarValue w f e k x) :
    ∃ n, Represents k x n ∧ Computes w f e n := by
  obtain ⟨raw, val, eq⟩ := h
  exact ⟨_, ⟨raw.isLt, eq⟩, val.val⟩

theorem Segment.store {rhs : σ → Except Semantics.Fault k.denote}
    (loc : Cde.Location σ k.denote)
    (slot : ∀ s f, P s f → Slot w f v b (bytes k) (bytes k))
    (eval : ∀ s f, P s f → ∃ y, rhs s = .ok y ∧ ScalarValue w f e k y)
    (write : ∀ s f, P s f → ∀ y n, Represents k y n →
      R (loc.set y s) (f.write b (bytes k) n)) :
    Segment w P [assign (varExpr v) e] (fun s => do return ((), loc.set (← rhs s) s))
      (resume (updated R)) := by
  apply Command.singleton
  intro s f pre k stk
  obtain ⟨y, eq, hy⟩ := eval s f pre
  obtain ⟨n, rep, val⟩ := hy.raw
  simp only [eq, Semantics.bind_ok, Semantics.pure_eq_ok]
  exact (slot s f pre).storeComputed val (by rw [bytes_width]; exact rep.1)
    (Runs.ok ⟨_, rfl, write s f pre y n rep⟩)

/-- The Cde emitter cancels the dereference of an address of a named variable. -/
theorem Fragment.store {rhs : σ → Except Semantics.Fault k.denote} {gen : Build Expr}
    (loc : Cde.Location σ k.denote)
    (slot : ∀ s f, P s f → Slot w f v b (bytes k) (bytes k))
    (eval : PureValue P (fun f e => ScalarValue w f e k) rhs gen)
    (write : ∀ s f, P s f → ∀ y n, Represents k y n →
      R (loc.set y s) (f.write b (bytes k) n)) :
    Fragment w P (fun s => do return ((), loc.set (← rhs s) s))
      (do
        let lhs ← ofExcept (deref (address (varExpr v)))
        emit (assign lhs (← gen))) (resume (updated R)) := by
  intro c d h
  obtain ⟨a, lower, val⟩ := eval c
  change (gen c >>= fun p => emit (assign (varExpr v) p.1) p.2) = _ at h
  rw [lower] at h
  change emit (assign (varExpr v) a) c = _ at h
  exact ⟨emit_names h, _, emit_ok h, Segment.store loc slot val write⟩

theorem Fragment.setFirst {rhs : k.denote × σ → Except Semantics.Fault k.denote} {gen : Build Expr}
    (keep : Stable P b)
    (eval : PureValue (extended w P v b k) (fun f e => ScalarValue w f e k) rhs gen) :
    Fragment w (extended w P v b k) (fun s => do return ((), (← rhs s, s.2)))
      (do
        let lhs ← ofExcept (deref (address (varExpr v)))
        emit (assign lhs (← gen))) (resume (updated (extended w P v b k))) := by
  refine Fragment.store (b := b) Cde.Location.fst ?_ eval ?_
  · rintro s f ⟨_, _, _, _, h⟩
    exact h.toSlot
  · rintro s f ⟨frame, ty, _, _, h⟩ y n rep
    exact ⟨keep s.2 f frame _ _, h.writeScalar ty rep⟩

theorem ScalarExpr.first {env : Cde.Dim.Env} {ρ : Cde.Region}
    {P : Invariant (ρ.denoteIn env)} :
    ScalarExpr (env := env) (ρ := .local (.scalar k) ρ) (k := k) w (extended w P v b k)
      (fun s => .ok s.1) ⟨pure (read (varExpr v))⟩ :=
  fun _ => ⟨_, rfl, fun _ _ h => ⟨_, rfl, h.2.value⟩⟩

/-- Run the body with the semantic state extended by the new value. The C
object remains allocated until block exit, even after this binder ends. -/
theorem Segment.newRef {code : List Stmt} {init : σ → Except Semantics.Fault k.denote}
    {body : k.denote × σ → Except Semantics.Fault (α × k.denote × σ)}
    {Q : Post (α × σ)} {inside : Post (α × k.denote × σ)}
    (keep : Stable P b) (ty : v.type = scalar k)
    (slot : ∀ s f, P s f → Slot w f v b (bytes k) (bytes k))
    (eval : ∀ s f, P s f → ∃ x, init s = .ok x ∧ ScalarValue w f e k x)
    (step : Segment w (extended w P v b k) code body inside)
    (forget : ∀ x cont stk c, inside x cont stk c → Q (x.1, x.2.2) cont stk c) :
    Segment w P (.init v.name #[.store #[] e] :: code)
      (fun s => do
        let x ← init s
        let (r, _, t) ← body (x, s)
        return (r, t)) Q := by
  intro s f pre tail cont stk
  obtain ⟨x, eq, value⟩ := eval s f pre
  obtain ⟨n, rep, val⟩ := value.raw
  simp only [eq, Semantics.bind_ok, List.cons_append]
  apply Runs.of_exec
  refine exec_nullSeq (.done ?_)
  apply (slot s f pre).initComputed val
  have work := step (x, s) _ ⟨keep s f pre _ _, (slot s f pre).writeScalar ty rep⟩ tail cont stk
  exact work.bind fun y c h => Runs.ok (forget y _ _ c h)

theorem returned.forget {r : Cde.Scalar} {z : r.denote × k.denote × σ}
    {cont : Cont} {stk : List Frame} {c : Config}
    (h : returned r (extended w P v b k) z cont stk c) :
    returned r P (z.1, z.2.2) cont stk c := by
  obtain ⟨f, n, rep, frame, eq⟩ := h
  exact ⟨f, n, rep, frame.1, eq⟩

theorem resume.forget {z : Unit × k.denote × σ} {cont : Cont} {stk : List Frame} {c : Config}
    (h : resume (updated (extended w P v b k)) z cont stk c) :
    resume (updated P) (z.1, z.2.2) cont stk c := by
  obtain ⟨f, eq, frame⟩ := h
  exact ⟨f, eq, frame.1⟩

end LeanGen.VerifiedCCde.Preservation
