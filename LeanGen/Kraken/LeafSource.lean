import LeanGen.Kraken.Compiler
import LeanGen.Semantics.Proc

/-! The scalar fast path inspects the recorded body of a final kernel. Relate
accepted descriptions to the *original* semantic interpretation by applying
the kernel's operation-by-operation derivation to the two backends. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
namespace LeanGen.Native.Leaf
open CdeTop CdeTop.Link

def body (e : Term) : Term := .app (.op "body") (.app (.op "ret") e)
def argument (e : Term) : Term := .app (.op "argBase") (body e)

/-- Meaning of the expression shapes consumed by the single-register compiler.
An inlined call binds its own argument. -/
inductive Evaluates : Term → UInt64 → UInt64 → Prop where
  | var {x} : Evaluates (.var 0) x x
  | lit {x} {n : Nat} :
      Evaluates (.app (.app (.op "lit") (.ty (.scalar .u64))) (.number n)) x n.toUInt64
  | add {a b x u v} : Evaluates a x u → Evaluates b x v →
      Evaluates (.app (.app (.app (.op "add") (.ty (.scalar .u64))) a) b) x (u + v)
  | mul {a b x u v} : Evaluates a x u → Evaluates b x v →
      Evaluates (.app (.app (.app (.op "mul") (.ty (.scalar .u64))) a) b) x (u * v)
  | call {name a e x u v} : Evaluates a x u → Evaluates e u v →
      Evaluates (.app (.reference name [.base .u64] .u64 (argument e)) a) x v

private def accepts : Term → Bool
  | .app f _ => accepts f
  | .op op => op == "lit" || op == "add" || op == "mul"
  | .var _ => true
  | .reference _ ps r _ => decide (ps = [.base .u64] ∧ r = .u64)
  | _ => false

private theorem Evaluates.accepts_op {t : Term} {x v} (h : Evaluates t x v) :
    accepts t = true := by cases h <;> rfl

private theorem add_inv {a b : Term} {x v}
    (h : Evaluates (.app (.app (.app (.op "add") (.ty (.scalar .u64))) a) b) x v) :
    ∃ l r, Evaluates a x l ∧ Evaluates b x r ∧ v = l + r := by
  generalize he : Term.app _ b = e at h
  cases h <;> simp at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨_, _, by assumption, by assumption, rfl⟩

private theorem mul_inv {a b : Term} {x v}
    (h : Evaluates (.app (.app (.app (.op "mul") (.ty (.scalar .u64))) a) b) x v) :
    ∃ l r, Evaluates a x l ∧ Evaluates b x r ∧ v = l * r := by
  generalize he : Term.app _ b = e at h
  cases h <;> simp at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨_, _, by assumption, by assumption, rfl⟩

variable (g : Generator)

private abbrev source := Semantics.kernelOperations (fun _ => 0)
private abbrev target := g.top.toOperations
private abbrev scope : Scope := { level := 1 }

private def expression {σ : Cde.Region} {t : Cde.Ty} (a : source.Exp σ t)
    (hs : σ = .closed) (ht : t = .scalar .u64) (v : UInt64) : Prop := by
  subst σ t
  exact a () = .ok v

private def statement {σ : Cde.Region} {t : Cde.Ty} (a : source.Stm σ t)
    (hs : σ = .closed) (ht : t = .scalar .u64) (v : UInt64) : Prop := by
  subst σ t
  exact a () = .ok (v, ())

private inductive Position : List Param → Cde.Scalar → Type where
  | result : Position [] .u64
  | entry : Position [.base .u64] .u64

private def checkProc (x : UInt64) : {ps : List Param} → {r : Cde.Scalar} →
    Position ps r → source.Proc ps r → (target g).Proc ps r → Prop
  | _, _, .result, a, b =>
    ∀ {e v}, b.describe scope = body e → Evaluates e x v → a 0 = .ok v
  | _, _, .entry, a, b =>
    ∀ {e v}, b.describe {} = argument e → Evaluates e x v → a 0 x = .ok v

/-- A recorded body accepted by the inliner agrees with the linked
source function at every input and every argument of a nested call. -/
def Inline {ps : List Param} {r : Cde.Scalar} (a : Semantics.Function ps r) (t : Term) : Prop :=
  ∀ (hp : ps = [.base .u64]) (hr : r = .u64), by
    subst ps r
    exact ∀ {e x v}, t = argument e → Evaluates e x v → a x = .ok v

private def relation (x : UInt64) : Operations.Relation source (target g) where
  exp σ t a b := ∀ {v}, Evaluates (b.describe scope) x v →
    ∀ (hs : σ = .closed) (ht : t = .scalar .u64), expression a hs ht v
  stm σ t a b := ∀ {e v}, b.describe scope = .app (.op "ret") e → Evaluates e x v →
    ∀ (hs : σ = .closed) (ht : t = .scalar .u64), statement a hs ht v
  proc _ _ a b := ∀ pos, checkProc g x pos a b
  symbol ps r a b := b.definition.params = ps ∧ b.definition.result = r ∧ Inline a b.definition.body

private theorem numeric (x : UInt64) (σ : Cde.Region) (k : Cde.Scalar) :
    (relation g x).toRelation.NumLaws σ k where
  lit := by
    intro a v h hs ht
    subst σ
    cases ht
    cases h
    rw [Cde.Scalar.toBits_u64]
    change Except.ok (ε := Semantics.Fault) a = .ok (UInt64.ofNat a.toNat)
    simp
  neg := by intro a b _ v h; exact False.elim (Bool.false_ne_true h.accepts_op)
  add := by
    intro a b ha c d hc v h hs ht
    subst σ
    cases ht
    obtain ⟨l₁, l₂, h₁, h₂, rfl⟩ := add_inv h
    have l := ha h₁ rfl rfl
    have r := hc h₂ rfl rfl
    unfold expression at l r ⊢
    change (do return (← a ()) + (← c ())) = _
    rw [l, r]
    rfl
  sub := by intro a b _ c d _ v h; exact False.elim (Bool.false_ne_true h.accepts_op)
  mul := by
    intro a b ha c d hc v h hs ht
    subst σ
    cases ht
    obtain ⟨l₁, l₂, h₁, h₂, rfl⟩ := mul_inv h
    have l := ha h₁ rfl rfl
    have r := hc h₂ rfl rfl
    unfold expression at l r ⊢
    change (do return (← a ()) * (← c ())) = _
    rw [l, r]
    rfl
  div := by intro a b _ c d _ v h; exact False.elim (Bool.false_ne_true h.accepts_op)
  equal := by intro a b _ c d _ v _ _ ht; cases ht
  lt := by intro a b _ c d _ v _ _ ht; cases ht
  gt := by intro a b _ c d _ v _ _ ht; cases ht

private def returns : Term → Bool
  | .app (.op op) _ => op == "ret"
  | _ => false

private theorem notReturn {t e : Term} (h : t = .app (.op "ret") e)
    (bad : returns t = false) : False := by
  subst t
  exact Bool.false_ne_true bad.symm

private theorem reject {t x v} (h : Evaluates t x v) (bad : accepts t = false) : False :=
  Bool.false_ne_true (bad.symm.trans h.accepts_op)

-- For other operations the head tag alone rules out selection by the fast path.
local macro "unselected" : tactic => `(tactic| (
  repeat' intro _
  exfalso
  first
    | (rename_i he hv hs ht; exact notReturn he rfl)
    | (rename_i hv hs ht; exact reject hv rfl)))

private theorem dead (x : UInt64) {σ : Cde.Region} {r : Cde.Scalar}
    (ps : List Param) (a : Call (source.Exp σ) r ps)
    (b : Recorded (Call (g.target.toOperations.Exp σ) r ps))
    (h : accepts (b.describe scope) = false) :
    (relation g x).calls σ r ps a (Link.call ps b) := by
  induction ps with
  | nil => exact fun ev _ _ => False.elim (reject ev h)
  | cons p ps ih =>
    cases p with
    | base =>
      intro u v _
      rw [Link.call]
      exact ih (a u) _ h
    | array =>
      intro n u v _
      rw [Link.call]
      exact ih (a u) _ h

private theorem ref_inv {name : String} {a b : Term} {x v}
    (h : Evaluates (.app (.reference name [.base .u64] .u64 b) a) x v) :
    ∃ e u, b = argument e ∧ Evaluates a x u ∧ Evaluates e u v := by
  generalize he : Term.app _ a = t at h
  cases h <;> simp at he
  obtain ⟨⟨_,rfl⟩,rfl⟩ := he
  exact ⟨_,_,rfl,by assumption,by assumption⟩

private theorem inline_call (x : UInt64) {σ : Cde.Region} {ps : List Param} {r : Cde.Scalar}
    {a : source.Symbol ps r} {b : (target g).Symbol ps r} (h : (relation g x).symbol ps r a b) :
    (relation g x).calls σ r ps (source.call a) ((target g).call b) := by
  obtain ⟨params,result,valid⟩ := h
  by_cases sig : ps = [.base .u64] ∧ r = .u64
  · obtain ⟨rfl,rfl⟩ := sig
    intro u v arg val hv hs ht
    subst σ
    change Evaluates (.app (.reference b.definition.name b.definition.params b.definition.result
      b.definition.body) (v.describe scope)) x val at hv
    rw [params,result] at hv
    obtain ⟨e,z,body,harg,hbody⟩ := ref_inv hv
    have hz : u () = .ok z := arg harg rfl rfl
    cases ht
    change (do (← (do return a (← u ()) : Except Semantics.Fault (Except Semantics.Fault UInt64)))) = .ok val
    rw [hz]
    exact valid rfl rfl body hbody
  · apply dead g x ps
    change accepts (.reference b.definition.name b.definition.params b.definition.result
      b.definition.body) = false
    rw [params,result,accepts]
    simp [sig]

private theorem laws (x : UInt64) : (relation g x).Laws where
  num := numeric g x _
  sizeOps := by intro σ; constructor <;> unselected
  convert := by unselected
  modConst := by unselected
  logAnd := by unselected
  and := by unselected
  or := by unselected
  cond := by unselected
  check := by unselected
  dim := by unselected
  fin := by unselected
  checkFin := by unselected
  forFin := by unselected
  arrayGet' := by unselected
  arraySet := by unselected
  borrow := by unselected
  load := by unselected
  store := by unselected
  fieldAddr := by unselected
  elementAddr := by unselected
  unit := by unselected
  seq := by unselected
  if_ := by unselected
  letL := by unselected
  newRef := by unselected
  newStorage := by unselected
  weaken := by unselected
  for_ := by unselected
  while_ := by unselected
  ret := by
    intro σ t _ a b ha e v he hv hs ht
    subst σ t
    change Term.app (.op "ret") (b.describe scope) = .app (.op "ret") e at he
    cases (Term.app.inj he).2
    have value := ha hv rfl rfl
    change a () = .ok v at value
    change (do return (← a (), ())) = .ok (v, ())
    rw [value]
    rfl
  procBody := by
    intro r a b ha pos
    cases pos
    intro e v he hv
    change Term.app (.op "body") _ = body e at he
    have value := ha (Term.app.inj he).2 hv rfl rfl
    change a () = .ok (v, ()) at value
    change (a ()).map Prod.fst = .ok v
    rw [value]
    rfl
  argBase := by
    intro k r ps hint a b h pos
    cases pos
    intro e v he hv
    refine h (a := fun _ => .ok x) (b := bound 0 ?_) ?_ .result (e := e) ?_ hv
    rotate_left 1
    · intro v hv _ _
      cases hv
      rfl
    · exact (Term.app.inj he).2
  argArray := by intro _ _ _ _ _ _ _ pos; cases pos
  call := inline_call g x

/-- All standalone kernels recognized by the unary selector compute the value
of their recorded expression under the direct interpreter. -/
theorem source_correct (p : Kernel [.base .u64] .u64) {e : Term} {x v : UInt64}
    (recorded : (p g.top).describe {} = argument e) (h : Evaluates e x v) :
    Semantics.evalKernel p x = .ok v := by
  have rel := (p.construction source (target g) (relation g x)).preserves (laws g x)
  exact rel .entry recorded h

/-- The induction for a module retains the semantic interpretation of
every earlier reference the selector might inline. -/
theorem inline_open {decls : List Prototype} {ps : List Param} {r : Cde.Scalar}
    (p : OpenKernel decls ps r) (prev : Symbols Semantics.Linked decls)
    (native : Symbols g.top.Symbol decls)
    (prior : ∀ {q} (i : Declared decls q), (native i).definition.params = q.params ∧
      (native i).definition.result = q.result ∧ Inline (prev i).value (native i).definition.body) :
    Inline (Semantics.openFunction p prev) ((p.build g.top native).describe {}) := by
  intro hp hr
  subst ps r
  intro e x v recorded h
  have inputs := p.construction source (target g) (relation g x)
    (fun {_} i => (prev i).value) native (fun i => prior i)
  exact (inputs.preserves (laws g x)) .entry recorded h

end LeanGen.Native.Leaf
