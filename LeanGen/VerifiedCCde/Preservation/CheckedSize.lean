import LeanGen.VerifiedCCde.Preservation.Evaluation

/-! The C size operations can fail inside a larger expression. Checks
are performed only after the operand prefixes have terminated. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Semantics (Fault)
variable {α : Type} {w : World} {base : Nat} {s t u v z : Context} {P : Assertion}
    {x y limit : Except Fault Nat} {V : Meaning α}
    {a b c p e : Expr} {test : Prop} [Decidable test]

abbrev sizesAt (w : World) (e : Expr) : Meaning Nat := fun f => SizeValue w f e

theorem Evaluation.guard (ok : ensure p s = .ok ((),t)) (runtime : ∀ f, P f → AbortAvailable w f)
    (guard : ∀ f, P f → Flag w f p (decide test)) (result : test → α)
    (pass : ∀ h f, P f → Durable base s V f (result h)) :
    Evaluation w base P s t (if h : test then .ok (result h) else .error .outOfBounds) V := by
  obtain ⟨_, code, _, locals, _⟩ := ensure_ok ok
  have eq : t.locals.size = s.locals.size := by rw [locals]
  refine ⟨Nat.le_of_eq eq.symm, _, code, ?_⟩
  intro f pre tail k stk
  apply Runs.of_exec
  refine exec_nullSeq (.done ((guard f pre).evaluates.ite ?_))
  by_cases h : test
  · simp only [h]
    exact Runs.ok ⟨_, rfl, pre, .refl .., fun g keep => pass h f pre g (keep.restrict (Nat.le_of_eq eq.symm))⟩
  · simp only [h]
    exact (runtime f pre).aborts

theorem Evaluation.checkFin {n : Nat} (h : Evaluation w base P s t x (sizesAt w a))
    (ok : ensure (cmp .lt a b) t = .ok ((), u))
    (runtime : ∀ f, P f → AbortAvailable w f)
    (bound : ∀ f, P f → SizeValue w f b n) :
    Evaluation w base P s u (do
      let i ← x
      if ht : i < n then return (⟨i, ht⟩ : Fin n) else throw .outOfBounds)
      (fun f i => SizeValue w f a i.val) := by
  refine h.chain 0 ?_
  intro i
  refine Evaluation.guard (test := i < n) (α := Fin n) ok ?_ ?_ (fun lt => ⟨i,lt⟩) ?_
  · exact fun f pre => runtime f pre.1
  · exact fun f pre => pre.2.now.less (bound f pre.1)
  · exact fun _ _ pre _ keep => pre.2 _ keep

theorem Evaluation.distance (l : Evaluation w base P s t x (sizesAt w a))
    (r : Evaluation w base P t u y (sizesAt w b))
    (ok : ensure (cmp .le a b) u = .ok ((),v)) (runtime : ∀ f, P f → AbortAvailable w f) :
    Evaluation w base P s v (do
      let i ← x
      let j ← y
      if i ≤ j then return j - i else throw .outOfBounds) (sizesAt w (arith .sub b a)) := by
  refine l.pairWith (fn := fun i j => if i ≤ j then .ok (j-i) else .error .outOfBounds) r (0,0) ?_
  intro i j
  exact Evaluation.guard (test := i ≤ j) ok (fun f pre => runtime f pre.1)
    (fun _ pre => pre.2.now.1.le pre.2.now.2) (fun _ => j-i)
    (fun le _ pre _ keep => (pre.2 _ keep).2.sub (pre.2 _ keep).1 le)

def limitSize (policy : Cde.SizeOverflow) (value limit : Nat) : Except Fault Nat :=
  match policy with
  | .reject => if value ≤ limit then .ok value else .error .outOfBounds
  | .clamp => .ok (min value limit)

theorem Evaluation.bounded {policy : Cde.SizeOverflow} {mul : Bool}
    (l : Evaluation w base P s t x (sizesAt w a))
    (r : Evaluation w base P t u y (sizesAt w b))
    (lim : Evaluation w base P u v limit (sizesAt w c))
    (ok : VerifiedCCde.bounded mul a b c policy v = .ok (e,z))
    (runtime : policy = .reject → ∀ f, P f → AbortAvailable w f) :
    Evaluation w base P s z
      (do limitSize policy (requested mul (← x) (← y)) (← limit)) (sizesAt w e) := by
  have first := l.pair (Z := together (sizesAt w a) (sizesAt w b)) r Prod.mk fun _ _ _ l r => ⟨l,r⟩
  suffices Evaluation w base P s z (do
      let ij ← (do return (← x, ← y) : Except Fault (Nat × Nat))
      limitSize policy (requested mul ij.1 ij.2) (← limit)) (sizesAt w e) by
    cases x <;> cases y <;> exact this
  refine first.pairWith (fn := fun ij n => limitSize policy (requested mul ij.1 ij.2) n)
    lim ((0,0),0) ?_
  rintro ⟨i,j⟩ n
  cases policy with
  | clamp =>
    obtain ⟨rfl, rfl⟩ := pure_ok ok
    apply Evaluation.immediate
    rintro f ⟨_, h⟩ d keep
    obtain ⟨⟨a,b⟩, c⟩ := h d keep
    exact SizeValue.clamp mul a b c
  | reject =>
    unfold VerifiedCCde.bounded at ok
    obtain ⟨_, _, check, result⟩ := bind_ok ok
    obtain ⟨rfl, rfl⟩ := pure_ok result
    refine Evaluation.guard (test := requested mul i j ≤ n) check
      (fun f pre => runtime rfl f pre.1) ?_ (fun _ => requested mul i j) ?_
    · rintro f ⟨_, h⟩
      obtain ⟨⟨a,b⟩, c⟩ := h.now
      exact SizeValue.guard mul a b c
    · rintro le f ⟨_, h⟩ d keep
      obtain ⟨⟨a,b⟩, c⟩ := h d keep
      exact SizeValue.within mul a b c le

end LeanGen.VerifiedCCde.Preservation
