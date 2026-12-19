import LeanGen.VerifiedCCde.Preservation.Prelude

/-! The same conditional abort implements checked indexing, size subtraction
and overflow rejection. A rejected operation performs no subsequent access. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Semantics (Fault)

variable {σ α β : Type} {w : World} {P R : Invariant σ} {s t u : Context}
    {x : σ → Except Fault α} {v : Store → α → Prop} {z : Store → β → Prop}
    {p a b e : Expr}

theorem Yields.guarded (h : Yields w P s t x R v)
    (ok : ensure p t = .ok ((), u))
    (runtime : ∀ st f, R st f → AbortAvailable w f)
    (g : α → σ → Except Fault β)
    (step : ∀ st f i, R st f → v f i → ∃ guard, Flag w f p guard ∧
      (guard = true → ∃ j, g i st = .ok j ∧ z f j) ∧
      (guard = false → g i st = .error .outOfBounds)) :
    Yields w P s u (fun st => x st >>= fun i => g i st) R z := by
  apply h.bind (g := g)
  refine ⟨_, (ensure_ok ok).2.1, Segment.checked ?_⟩
  rintro ⟨i, st⟩ f ⟨pre, value⟩
  obtain ⟨guard, test, yes, no⟩ := step st f i pre value
  refine ⟨guard, test, ?_, ?_⟩
  · intro good
    obtain ⟨j, eq, r⟩ := yes good
    exact ⟨(j,st), by dsimp only; rw [eq]; rfl, pre, r⟩
  · intro bad
    exact ⟨by dsimp only; rw [no bad]; rfl, runtime st f pre⟩

theorem Yields.checkFin {idx : σ → Except Fault Nat} {n : Nat}
    (h : Yields w P s t idx R (fun f => SizeValue w f a))
    (ok : ensure (cmp .lt a b) t = .ok ((), u))
    (runtime : ∀ st f, R st f → AbortAvailable w f)
    (bound : ∀ st f, R st f → SizeValue w f b n) :
    Yields w P s u (fun st => idx st >>= fun i =>
      if ht : i < n then .ok (⟨i, ht⟩ : Fin n) else .error .outOfBounds)
      R (fun f j => SizeValue w f a j.val) := by
  apply h.guarded ok runtime (fun i _ =>
    if ht : i < n then .ok (⟨i, ht⟩ : Fin n) else .error .outOfBounds)
  intro st f i pre val
  refine ⟨_, val.less (bound st f pre), ?_, ?_⟩
  · intro lt
    have hlt : i < n := by simpa using lt
    exact ⟨⟨i, hlt⟩, by simp [hlt], val⟩
  · intro ge
    simp [show ¬i < n by simpa using ge]

theorem Yields.arrayRead {k : Cde.Scalar} {xs : Array k.denote}
    {idx : σ → Except Fault (Fin xs.size)}
    (h : Yields w P s t idx R (fun f i => SizeValue w f b i.val)) (lp : LP64 w)
    (access : ∀ st f, R st f → ∃ d, Buffer f.mem d k xs ∧ PointerValue w f a k d 0) :
    Yields w P s t (fun st => do let i ← idx st; return xs[i.val])
      R (fun f => ScalarValue w f (read (elementLval a b k)) k) := by
  apply h.map (fun _ i => xs[i.val])
  intro st f i pre val
  obtain ⟨_, buf, ptr⟩ := access st f pre
  exact buf.readAt lp ptr val i.isLt

end LeanGen.VerifiedCCde.Preservation
