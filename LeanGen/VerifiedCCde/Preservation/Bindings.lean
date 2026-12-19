import LeanGen.VerifiedCCde.Preservation.Vector

/-! Relate source binders to their actual C operands. A binder is immutable
even if it holds a pointer into mutable storage. The scalar and array cases at
function entry are derived solely from the C argument cells. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Cde (Region Ty Dim)
open Native (Actual)

abbrev StorageRel (env : Dim.Env) := (t : Ty) → ValueRel (t.denoteIn env)

def interpretation {env : Dim.Env} (w : World) (storage : StorageRel env) : StorageRel env
  | .scalar k => scalarMeaning w k
  | .index => SizeValue w
  | .fin _ => fun f e i => SizeValue w f e i.val
  | .bool => Flag w
  | .array n (.scalar k) => Slice w k (n.eval env)
  | t => storage t

def Bindings {env : Dim.Env} (w : World) (base : Nat) (P : Assertion) (s : Context)
    (storage : StorageRel env) (R : Relation env) : Prop :=
  ∀ {ρ t a b}, R.exp ρ t a b →
    ∃ (v : t.denoteIn env) (e : Expr), a = (fun _ => .ok v) ∧ b.run = pure e ∧
      ∀ f, P f → Durable base s (fun g => interpretation w storage t g e) f v

variable {env : Dim.Env} {R S : Relation env} {w : World} {base : Nat} {P : Assertion}
    {s t : Context} {storage : StorageRel env} {ρ : Region} {ty : Ty}
    {x : (Source env).Exp ρ ty} {a : Exp ρ ty} {f g : Store}
    {k : Cde.Scalar} {i b : Nat} {xs : Array k.denote} {args : List Actual}

theorem Bindings.empty : Bindings w base P s storage (Preservation.empty env) := by
  intro _ _ _ _ h
  exact False.elim h

theorem Bindings.rule (h : Bindings w base P s storage R) (bound : R.exp ρ ty x a)
    (st : ρ.denoteIn env) :
    Rule w base P s (x st) a.run (interpretation w storage ty) := by
  obtain ⟨v,e,val,gen,ok⟩ := h bound
  change x = (fun _ => .ok v) at val
  change a.run = pure e at gen
  rw [val,gen]
  exact Rule.immediate ok

theorem Bindings.bind (h : Bindings w base P s storage R) (v : ty.denoteIn env) (e : Expr)
    (val : ∀ f, P f → Durable base s (fun g => interpretation w storage ty g e) f v) :
    Bindings w base P s storage (R.bind (σ := ρ) (t := ty) (fun _ => .ok v) ⟨pure e⟩) := by
  intro _ _ _ _ bound
  cases bound with
  | here => exact ⟨v, e, rfl, rfl, val⟩
  | outer old => exact h old

theorem Bindings.advance (h : Bindings w base P s storage R) (le : s.locals.size ≤ t.locals.size) :
    Bindings w base P t storage R := by
  intro _ _ _ _ bound
  obtain ⟨v,e,val,gen,ok⟩ := h bound
  exact ⟨v, e, val, gen, fun f pre _ keep => ok f pre _ (keep.restrict le)⟩

theorem Dimensions.advance (h : Dimensions w base P s env) (vis : Visible s t) :
    Dimensions w base P t env := by
  intro i e found f pre g keep
  rw [vis.dimensions] at found
  exact h i e found f pre g (keep.restrict vis.size)

theorem Keeps.array (h : Keeps base i f g) (bound : b < base) {j : Nat} (arg : ArrayInput f j k xs b) :
    ArrayInput g j k xs b :=
  ⟨arg.1, h.input arg.2.1, h.pointer arg.2.2.1, h.buffer bound arg.2.2.2⟩

theorem ArrayInput.length (h : ArrayInput f i k xs b) (lp : LP64 w) :
    SizeValue w f (read (varExpr (scalarAt i .u64))) xs.size := by
  have v := SizeValue.ofInteger (h.2.1.value lp).integer
  rw [show xs.size.toUInt64.toNat = xs.size from Nat.mod_eq_of_lt h.1] at v
  exact v

/-- Identify the caller-owned buffers before fresh local blocks are allocated. -/
def Supplied (base : Nat) (f : Store) : Nat → List Actual → Prop
  | _, [] => True
  | i, .scalar k x :: tail => Input f i k x ∧ Supplied base f (i+1) tail
  | i, .array k xs :: tail =>
    (∃ b, b < base ∧ ArrayInput f i k xs b) ∧ Supplied base f (i+2) tail

theorem Inputs.supplied (argsOk : Inputs f i args)
    (bound : ∀ b blk, f.mem.blocks b = some blk → b < base) :
    Supplied base f i args := by
  induction args generalizing i with
  | nil => trivial
  | cons a rest ih =>
    cases a with
    | scalar => exact ⟨argsOk.1, ih argsOk.2⟩
    | array =>
      obtain ⟨b, input⟩ := argsOk.1
      obtain ⟨_, block, _⟩ := input.2.2.2.2
      exact ⟨⟨b, bound _ _ block, input⟩, ih argsOk.2⟩

theorem Supplied.inputs (h : Supplied base f i args) : Inputs f i args := by
  induction args generalizing i with
  | nil => trivial
  | cons a rest ih =>
    cases a with
    | scalar => exact ⟨h.1, ih h.2⟩
    | array =>
      obtain ⟨b, _, input⟩ := h.1
      exact ⟨⟨b, input⟩, ih h.2⟩

theorem Keeps.supplied (h : Keeps base i f g) {j : Nat} (input : Supplied base f j args) :
    Supplied base g j args := by
  induction args generalizing j with
  | nil => trivial
  | cons a rest ih =>
    cases a with
    | scalar => exact ⟨h.input input.1, ih input.2⟩
    | array =>
      obtain ⟨b, bound, arg⟩ := input.1
      exact ⟨⟨b, bound, h.array bound arg⟩, ih input.2⟩

theorem Dimensions.array (h : Dimensions w base P s env) (lp : LP64 w)
    (size : xs.size = env s.dimensions.size)
    (arg : ∀ f, P f → ∃ b, b < base ∧ ArrayInput f s.params.size k xs b) :
    Dimensions w base P (pushArray s k) env := by
  intro i e found f pre g keep
  change (s.dimensions.push (read (varExpr (formal s word 8))))[i]? = some e at found
  rw [Array.getElem?_push] at found
  split at found
  · rename_i eq
    subst i
    cases found
    obtain ⟨_, bound, ar⟩ := arg f pre
    rw [← size]
    exact (keep.array bound ar).length lp
  · exact h i e found f pre g keep

theorem Formals.bindings (h : Formals env R s args S t) (lp : LP64 w)
    (old : Bindings w base P s storage R) (dims : Dimensions w base P s env)
    (supplied : ∀ f, P f → Supplied base f s.params.size args) :
    Bindings w base P t storage S ∧ Dimensions w base P t env := by
  induction h with
  | nil => exact ⟨old,dims⟩
  | @scalar R S s t k x rest next ih =>
    let e := read (varExpr (scalarAt s.params.size k))
    have value : ∀ f, P f → Durable base s (scalarAtExpr w k e) f x :=
      fun f pre _ keep => (keep.input (supplied f pre).1).value lp
    refine ih (Bindings.advance (old.bind (ty := .scalar k) (ρ := .empty) x e value) (Nat.le_refl _))
      (dims.advance ⟨rfl, Nat.le_refl _, rfl⟩) ?_
    intro f pre
    simp only [pushParam, Array.size_push]
    exact (supplied f pre).2
  | @array R S s t k xs rest size next ih =>
    let n := Dim.param s.dimensions.size
    let v := formal (pushParam s (formal s word 8)) (ptr (VerifiedCCde.scalar k)) 8
    let e := read (varExpr v)
    have pos : v = arrayVar (s.params.size+1) k := by
      simp only [v, formal, pushParam, Array.size_push]
      rfl
    have value : ∀ f, P f → Durable base s
        (fun g => Slice w k (n.eval env) g e) f (xs.toVector.cast size) := by
      intro f pre g keep
      obtain ⟨_, bound, ar⟩ := (supplied f pre).1
      unfold e
      rw [pos]
      exact (keep.array bound ar).slice lp size
    refine ih (Bindings.advance (t := pushArray s k) (old.bind (ty := .array n (.scalar k)) (ρ := .empty)
      (xs.toVector.cast size) e value) (Nat.le_refl _))
      (dims.array lp size (fun f pre => (supplied f pre).1)) ?_
    intro f pre
    simp only [pushArray, pushParam, Array.size_push]
    exact (supplied f pre).2

theorem Formals.noSymbols (h : Formals env R s args S t)
    (none : ∀ {ps r a b}, R.symbol ps r a b → False) :
    ∀ {ps r a b}, S.symbol ps r a b → False := by
  induction h with
  | nil => exact none
  | scalar _ ih | array _ _ ih => exact ih none

end LeanGen.VerifiedCCde.Preservation
