import LeanGen.VerifiedCCde.Preservation.ArrayWrite

/-! Uniqueness of the observable outcome of a C body. Even if the order of
evaluation varies, two universal execution proofs must agree at the first
return or abort. An infinite execution cannot pass either boundary. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Semantics (Fault)

variable {α : Type} {w : World} {c : Config} {P Q : Config → Prop}
    {r : Cde.Scalar} {result : α → r.denote} {data : α → Store → Prop}

private def Boundary (w : World) (c : Config) : Prop :=
  c.1 ≠ .wrong ∧ ∀ l d, w.next c l d → Internal l → d.1 = .wrong

private theorem next_safe {l d} (step : w.next c l d) : c.1 ≠ .wrong := by
  intro eq
  have move := step.1.1
  rw [eq] at move
  cases move

private theorem at_boundary (endP : ∀ s, P s → Boundary w s) (run : Reaches w P c)
    (stop : Boundary w c) : P c := by
  cases run with
  | done p => exact p
  | step progress inside next =>
    obtain ⟨l,d,mv⟩ := progress
    have bad := stop.2 l d mv (inside l d mv)
    cases next l d mv with
    | done p => exact False.elim ((endP d p).1 bad)
    | step progress =>
      obtain ⟨_,_,mv'⟩ := progress
      exact False.elim (next_safe mv' bad)

private theorem meet (endP : ∀ s, P s → Boundary w s) (endQ : ∀ s, Q s → Boundary w s)
    (left : Reaches w P c) (right : Reaches w Q c) : ∃ d, P d ∧ Q d := by
  induction left with
  | done p => exact ⟨_, p, at_boundary endQ right (endP _ p)⟩
  | step progress inside next ih =>
    cases right with
    | done q => exact ⟨_, at_boundary endP (.step progress inside next) (endQ _ q), q⟩
    | step _ _ more =>
      obtain ⟨l,d,mv⟩ := progress
      exact ih l d mv (more l d mv)

private theorem no_infinite (endP : ∀ s, P s → Boundary w s) (run : Reaches w P c)
    (inf : Forever w c) : False := by
  induction run with
  | done p =>
    obtain ⟨⟨l,d,mv⟩,next⟩ := inf.unfold
    obtain ⟨inside,forever⟩ := next l d mv
    obtain ⟨_,_,mv'⟩ := forever.unfold.1
    exact next_safe mv' ((endP _ p).2 l d mv inside)
  | step progress _ _ ih =>
    obtain ⟨l,d,mv⟩ := progress
    exact ih l d mv (inf.unfold.2 l d mv).2

private def observed (r : Cde.Scalar) (data : α → Store → Prop) (result : α → r.denote) :
    Except Fault α → Config → Prop
  | .ok x => finished r data result .stop [] x
  | .error .outOfBounds => Aborted
  | .error _ => fun _ => False

private theorem boundary_of_observed {out : Except Fault α}
    (h : observed r data result out c) : Boundary w c := by
  cases out with
  | ok x =>
    obtain ⟨f,n,bs,_,_,rfl⟩ := h
    refine ⟨by simp, ?_⟩
    rintro l ⟨d,log⟩ step inside
    have move := step.1.1
    cases move <;> first | rfl | exact False.elim inside
  | error err =>
    cases err <;> try contradiction
    have halt := h.1
    refine ⟨by rw [halt]; simp, ?_⟩
    rintro l ⟨d,log⟩ step _
    have move := step.1.1
    rw [halt] at move
    cases move

private theorem observe {x : Except Fault α}
    (h : Runs w x (finished r data result .stop []) c) :
    (x = .error .diverged ∧ Forever w c) ∨ Reaches w (observed r data result x) c := by
  cases x with
  | ok => exact .inr h
  | error e =>
    cases e <;> first | exact .inr h | exact .inl ⟨rfl,h⟩ | contradiction

private theorem same_observation
    (unique : ∀ x y f, result x = result y → data x f → data y f → x = y)
    {x y : Except Fault α} (left : observed r data result x c)
    (right : observed r data result y c) : x = y := by
  cases x with
  | ok x =>
    obtain ⟨⟨a,m,log⟩,n,bs,rep,hx,rfl⟩ := left
    cases y with
    | ok y =>
      obtain ⟨⟨a',m',log'⟩,n',bs',rep',hy,eq⟩ := right
      simp only [Prod.mk.injEq, State.ret.injEq, Val.int.injEq, Int.ofNat_inj] at eq
      obtain ⟨⟨rfl,_,rfl,_,rfl⟩,rfl⟩ := eq
      exact congrArg Except.ok (unique x y _ (rep.2.symm.trans rep'.2) hx hy)
    | error err =>
      cases err <;> try contradiction
      cases right.1
  | error err =>
    cases err <;> try contradiction
    cases y with
    | error err => cases err <;> first | rfl | contradiction
    | ok y =>
      obtain ⟨_,_,_,_,_,rfl⟩ := right
      cases left.1

theorem BodyRuns.unique {x y : Except Fault α} {body : FunctionBody} {f : Store}
    (left : BodyRuns w body f x r result data) (right : BodyRuns w body f y r result data)
    (unique : ∀ a b g, result a = result b → data a g → data b g → a = b) : x = y := by
  have terminal (o : Except Fault α) (s : Config) (h : observed r data result o s) :
      Boundary w s := boundary_of_observed h
  rcases observe (left .stop []) with ⟨rfl,inf⟩ | l <;>
    rcases observe (right .stop []) with ⟨rfl,inf'⟩ | r'
  · rfl
  · exact False.elim (no_infinite (terminal _) r' inf)
  · exact False.elim (no_infinite (terminal _) l inf')
  · obtain ⟨_,hx,hy⟩ := meet (terminal _) (terminal _) l r'
    exact same_observation unique hx hy

private theorem Input.unique {f : Store} {i : Nat} {k : Cde.Scalar} {x y : k.denote}
    (a : Input f i k x) (b : Input f i k y) : x = y := by
  obtain ⟨_,loc,_,hx⟩ := a
  obtain ⟨_,loc',_,hy⟩ := b
  cases Option.some.inj (loc.symm.trans loc')
  have eq := Int.ofNat_inj.mp (Option.some.inj (hx.symm.trans hy))
  exact (k.ofBits_toBits x).symm.trans ((congrArg k.ofBits eq).trans (k.ofBits_toBits y))

theorem Mutable.unique {f : Store} {i b : Nat} {k : Cde.Scalar}
    {xs ys : Array k.denote} (a : Mutable f i k xs b) (d : Mutable f i k ys b) : xs = ys := by
  have len := congrArg UInt64.toNat (a.input.2.1.unique d.input.2.1)
  rw [show xs.size.toUInt64.toNat = xs.size from Nat.mod_eq_of_lt a.input.1,
      show ys.size.toUInt64.toNat = ys.size from Nat.mod_eq_of_lt d.input.1] at len
  apply Array.ext len
  intro j hj hj'
  obtain ⟨_,x,hx⟩ := a.input.2.2.2.atIndex j hj
  obtain ⟨_,y,hy⟩ := d.input.2.2.2.atIndex j hj'
  have eq := (hx.unique hy.load).2.2.2
  simp only [Val.int.injEq, Int.ofNat_inj] at eq
  cases eq
  exact x.2.symm.trans y.2

/-- Scalar outcomes are determined by the returned value. -/
theorem BodyRuns.scalar_iff {x : Except Fault r.denote} {body : FunctionBody} {f : Store}
    {post : r.denote → Store → Prop} (run : BodyRuns w body f x r id post)
    (out : Except Fault r.denote) : x = out ↔ BodyRuns w body f out r id post :=
  ⟨fun eq => eq ▸ run, fun h => run.unique h (fun _ _ _ eq _ _ => eq)⟩

/-- In-place execution determines both the scalar and every element in the
original caller buffer. -/
theorem BodyRuns.mutable_iff {k : Cde.Scalar} {x : Except Fault (r.denote × Array k.denote)}
    {body : FunctionBody} {f : Store} {i b : Nat}
    (run : BodyRuns w body f x r Prod.fst (fun a g => Mutable g i k a.2 b))
    (out : Except Fault (r.denote × Array k.denote)) :
    x = out ↔ BodyRuns w body f out r Prod.fst (fun a g => Mutable g i k a.2 b) :=
  ⟨fun eq => eq ▸ run, fun h =>
    run.unique h (fun _ _ _ eq a d => Prod.ext eq (a.unique d))⟩

end LeanGen.VerifiedCCde.Preservation
