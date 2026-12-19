import LeanGen.VerifiedCCde.Preservation.CallArguments
import LeanGen.VerifiedCCde.Preservation.Choice

/-! The expression part of the fundamental lemma for kernels.
Separate memory operations and branch selection from the arithmetic rules. -/

set_option autoImplicit false

namespace LeanGen.VerifiedCCde.Preservation
open LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic

open Cde (Region Ty Dim)
open CdeTop.Operations (Derives Form)

structure Model (env : Dim.Env) where
  world : World
  target : LP64 world
  base : Nat
  storage : StorageRel env
  valid : Context → Assertion
  live : (ρ : Region) → ρ.denoteIn env → Assertion
  outer : ∀ {ρ cell} (st : (Region.local cell ρ).denoteIn env) f,
    live (.local cell ρ) st f → live ρ st.2 f
  empty : ∀ f, live .empty () f

abbrev Model.meaning {env : Dim.Env} (m : Model env) := interpretation m.world m.storage

structure Scope {env : Dim.Env} (m : Model env) (R : Relation env)
    (s : Context) (P : Assertion) {ρ : Region} (st : ρ.denoteIn env) : Prop where
  calls : Calls m.world P R
  bindings : Bindings m.world m.base P s m.storage R
  dims : Dimensions m.world m.base P s env
  valid : ∀ f, P f → ∀ g, Keeps m.base s.locals.size f g → m.valid s g
  live : ∀ f, P f → ∀ g, Keeps m.base s.locals.size f g → m.live ρ st g

def Expression {env : Dim.Env} (m : Model env) (R : Relation env) {ρ : Region} {t : Ty}
    (a : (Source env).Exp ρ t) (b : Exp ρ t) : Prop :=
  ∀ {P s} (st : ρ.denoteIn env), Scope m R s P st →
    Rule m.world m.base P s (a st) b.run (m.meaning t)

variable {env : Dim.Env} {m : Model env} {R : Relation env}
    {ρ r : Region} {t : Ty} {n : Dim}

theorem Expression.check [Cde.ByValue t]
    {p : (Source env).Exp ρ .bool} {q : Exp ρ .bool}
    {x : (Source env).Exp ρ t} {a : Exp ρ t}
    (test : Expression m R p q) (val : Expression m R x a) :
    Expression m R ((Source env).check p x) (backend.check q a) :=
  fun st ctx => Rule.check (test st ctx) (val st ctx)

theorem Expression.weaken {cell : Ty} {x : (Source env).Exp ρ t} {a : Exp ρ t}
    (h : Expression m R x a) :
    Expression m R ((Source env).weaken (τ := cell) x) (backend.weaken a) :=
  fun st ctx => h st.2 ⟨ctx.calls, ctx.bindings, ctx.dims, ctx.valid, fun f pre g keep => m.outer st g (ctx.live f pre g keep)⟩

theorem Scope.strengthen {s : Context} {P Q : Assertion} {st : ρ.denoteIn env}
    (ctx : Scope m R s P st) (sub : ∀ f, Q f → P f) : Scope m R s Q st := by
  refine ⟨Calls.mono ctx.calls sub,?_,fun i e eq f h => ctx.dims i e eq f (sub _ h),
    fun f h => ctx.valid f (sub _ h), fun f h => ctx.live f (sub _ h)⟩
  intro _ _ _ _ bound
  obtain ⟨v,e,src,gen,val⟩ := ctx.bindings bound
  exact ⟨v,e,src,gen,fun f h => val f (sub _ h)⟩

theorem Expression.under {s : Context} {P : Assertion} {st : ρ.denoteIn env}
    {x : (Source env).Exp ρ t} {a : Exp ρ t}
    (h : Expression m R x a) (ctx : Scope m R s P st) :
    Under m.world m.base P s (x st) a.run (m.meaning t) :=
  fun _ sub => h st (ctx.strengthen sub)

theorem Under.flag {P : Assertion} {s : Context} (x : Bool) :
    Under m.world m.base P s (.ok x) (pure (boolean x)) (Flag m.world) := by
  intro Q _
  refine Rule.immediate fun _ _ _ _ => ⟨rfl,.pure ?_⟩
  cases x <;> unfold boolean value <;> rw [pureVal] <;> rfl

theorem Expression.and {x y : (Source env).Exp ρ .bool} {a b : Exp ρ .bool}
    (l : Expression m R x a) (r : Expression m R y b) :
    Expression m R ((Source env).and x y) (backend.and a b) :=
  fun st ctx => Rule.choice (.flag m.target) (l st ctx) (r.under ctx) (.flag (m := m) false)

theorem Expression.or {x y : (Source env).Exp ρ .bool} {a b : Exp ρ .bool}
    (l : Expression m R x a) (r : Expression m R y b) :
    Expression m R ((Source env).or x y) (backend.or a b) :=
  fun st ctx => Rule.choice (.flag m.target) (l st ctx) (.flag (m := m) true) (r.under ctx)

theorem Expression.cond [Cde.ByValue t]
    {p : (Source env).Exp ρ .bool} {q : Exp ρ .bool}
    {x y : (Source env).Exp ρ t} {a b : Exp ρ t}
    (copy : Material m.world (m.meaning t)) (test : Expression m R p q)
    (l : Expression m R x a) (r : Expression m R y b) :
    Expression m R ((Source env).cond p x y) (backend.cond q a b) :=
  fun st ctx => Rule.choice copy (test st ctx) (l.under ctx) (r.under ctx)

/-- Only the representation of memory and the operations that project
from it are abstract in the expression induction. -/
structure ExpressionLaws {env : Dim.Env} (m : Model env) : Prop where
  pointer {r : Region} {t : Ty} : Material m.world (m.meaning (.ptr t r))
  array {R : Relation env} {ρ : Region} {n : Dim} {t : Ty}
      {x : (Source env).Exp ρ (.array n t)} {a : Exp ρ (.array n t)}
      {i : (Source env).Exp ρ (.fin n)} {b : Exp ρ (.fin n)} :
    (∀ k, t ≠ .scalar k) → Expression m R x a → Expression m R i b →
      Expression m R ((Source env).arrayGet' x i) (backend.arrayGet' a b)
  borrow {R : Relation env} {ρ r : Region} {t : Ty} (path : Cde.Suffix r ρ)
      {x : (Source env).Exp ρ (.ptr t r)} {a : Exp ρ (.ptr t r)} :
    Expression m R x a →
      Expression m R (@Cde.borrow (Source env) _ _ _ path x) (@Cde.borrow backend _ _ _ path a)
  load {R : Relation env} {ρ r : Region} {t : Ty} (path : Cde.Suffix r ρ)
      {x : (Source env).Exp ρ (.ptr t r)} {a : Exp ρ (.ptr t r)} :
    Expression m R x a →
      Expression m R (@Cde.load (Source env) _ _ _ path x) (@Cde.load backend _ _ _ path a)
  field {R : Relation env} {ρ r : Region} {t u : Ty} (field : Cde.Field t u)
      {x : (Source env).Exp ρ (.ptr t r)} {a : Exp ρ (.ptr t r)} :
    Expression m R x a →
      Expression m R ((Source env).fieldAddr x field) (backend.fieldAddr a field)
  element {R : Relation env} {ρ r : Region} {n : Dim} {t : Ty}
      {x : (Source env).Exp ρ (.ptr (.array n t) r)} {a : Exp ρ (.ptr (.array n t) r)}
      {i : (Source env).Exp ρ (.fin n)} {b : Exp ρ (.fin n)} :
    Expression m R x a → Expression m R i b →
      Expression m R ((Source env).elementAddr x i) (backend.elementAddr a b)

theorem ExpressionLaws.material (laws : ExpressionLaws m) (t : Ty) [h : Cde.ByValue t] :
    Material m.world (m.meaning t) := by
  cases h with
  | scalar k => exact .scalar m.target k
  | bool => exact .flag m.target
  | index => exact .index m.target
  | fin n => exact .fin m.target (n.eval env)
  | ptr => exact laws.pointer

theorem Expression.array (laws : ExpressionLaws m)
    {x : (Source env).Exp ρ (.array n t)} {a : Exp ρ (.array n t)}
    {i : (Source env).Exp ρ (.fin n)} {b : Exp ρ (.fin n)}
    (arg : Expression m R x a) (idx : Expression m R i b) :
    Expression m R ((Source env).arrayGet' x i) (backend.arrayGet' a b) := by
  by_cases scalar : ∃ k, t = .scalar k
  · obtain ⟨k, rfl⟩ := scalar
    exact fun st ctx => Rule.arrayGet (k := k) (x := x) (a := a) (i := i) (b := b)
      m.target (arg st ctx) (idx st ctx)
  · exact laws.array (fun k eq => scalar ⟨k,eq⟩) arg idx

def Applying {ps : List CdeTop.Param} {k : Cde.Scalar} (m : Model env) (R : Relation env)
    (a : CdeTop.Call ((Source env).Exp ρ) k ps) (b : CdeTop.Call (Exp ρ) k ps) :=
  ∀ {P s} (st : ρ.denoteIn env), Scope m R s P st →
    ∃ name x gen, a = Semantics.applyProc (env := env) (r := k) ps x ∧
      b = applyCall (r := k) name false ps gen ∧
      PartialCall m.world m.base P s name k ps (x st) gen

def ExpressionCase (m : Model env) (R : Relation env) :
    (q : Form) → q.denote (Semantics.kernelOperations env) → q.denote target.toOperations → Prop
  | .exp _ _, a, b => Expression m R a b
  | .call ρ ps k, a, b => Applying (ρ := ρ) (ps := ps) (k := k) m R a b
  | _, _, _ => True

set_option maxHeartbeats 2400000 in
theorem expressions (laws : ExpressionLaws m) {q : Form} {a b} (d : Derives R q a b) :
    ExpressionCase m R q a b := by
  induction d with
  | bound h =>
    intro P s st ctx
    exact Bindings.rule ctx.bindings h st
  | lit v => intro P s st ctx; exact Numeric.lit m.target v
  | neg _ a => intro P s st ctx; exact Numeric.neg m.target (a st ctx)
  | add _ _ a b =>
    intro P s st ctx
    exact Numeric.add m.target (a st ctx) (b st ctx)
  | sub _ _ a b =>
    intro P s st ctx
    exact Numeric.sub m.target (a st ctx) (b st ctx)
  | mul _ _ a b =>
    intro P s st ctx
    exact Numeric.mul m.target (a st ctx) (b st ctx)
  | div _ _ a b =>
    intro P s st ctx
    exact Numeric.div m.target (a st ctx) (b st ctx)
  | equal _ _ a b =>
    intro P s st ctx
    exact Numeric.equal m.target (a st ctx) (b st ctx)
  | lt _ _ a b =>
    intro P s st ctx
    exact Numeric.lt m.target (a st ctx) (b st ctx)
  | gt _ _ a b =>
    intro P s st ctx
    exact Numeric.gt m.target (a st ctx) (b st ctx)
  | mod _ _ a b =>
    intro P s st ctx
    exact Numeric.mod m.target (a st ctx) (b st ctx)
  | math _ _ a b =>
    intro P s st ctx
    exact Numeric.math m.target _ (a st ctx) (b st ctx)
  | bitwise _ _ a b =>
    intro P s st ctx
    exact Numeric.bitwise m.target _ (a st ctx) (b st ctx)
  | convert _ a => intro P s st ctx; exact Numeric.convert m.target _ (a st ctx)
  | dim n => intro P s st ctx; exact Index.dim ctx.dims n
  | fin i => intro P s st ctx; exact FiniteIndex.fin i
  | checkFin _ a => intro P s st ctx; exact Index.checkFin ctx.dims _ (a st ctx)
  | ofByte _ a => intro P s st ctx; exact Index.ofByte m.target (a st ctx)
  | toUInt64 _ a => intro P s st ctx; exact Index.toUInt64 (a st ctx)
  | sizeAdd _ _ _ a b c =>
    intro P s st ctx
    exact Index.add _ (a st ctx) (b st ctx) (c st ctx)
  | sizeMul _ _ _ a b c =>
    intro P s st ctx
    exact Index.mul _ (a st ctx) (b st ctx) (c st ctx)
  | distance _ _ a b => intro P s st ctx; exact Index.distance (a st ctx) (b st ctx)
  | indexDiv _ _ a b => intro P s st ctx; exact Index.div m.target (a st ctx) (b st ctx)
  | indexMod _ _ a b => intro P s st ctx; exact Index.mod m.target (a st ctx) (b st ctx)
  | indexLt _ _ a b => intro P s st ctx; exact Index.lt (a st ctx) (b st ctx)
  | indexEq _ _ a b => intro P s st ctx; exact Index.equal (a st ctx) (b st ctx)
  | and _ _ a b => exact Expression.and a b
  | or _ _ a b => exact Expression.or a b
  | cond _ _ _ a b c => exact Expression.cond (laws.material _) a b c
  | check _ _ a b => exact Expression.check a b
  | arrayGet _ _ a b => exact Expression.array laws a b
  | borrow _ a => exact laws.borrow _ a
  | load _ a => exact laws.load _ a
  | fieldAddr f _ a => exact laws.field f a
  | elementAddr _ _ a b => exact laws.element a b
  | weaken _ a => exact Expression.weaken a
  | @invoke _ σ ps k a b sym =>
    intro P s st ctx
    obtain ⟨fn,eq,call⟩ := ctx.calls sym
    subst b
    exact ⟨fn.name,fun _ => .ok (Semantics.enter ps a),pure #[],rfl,rfl,PartialCall.start call⟩
  | @baseArg _ σ k r ps f g x y _ _ hf hx =>
    intro P s st ctx
    obtain ⟨name,fn,gen,rfl,rfl,call⟩ := hf st ctx
    exact ⟨name,fun st => do return (← fn st) (← x st),
      (do return (← gen).push (← y.run)),rfl,rfl,call.baseArg (hx st ctx)⟩
  | @arrayArg _ σ n k r ps f g x y _ _ hf hx =>
    intro P s st ctx
    obtain ⟨name,fn,gen,rfl,rfl,call⟩ := hf st ctx
    exact ⟨name,fun st => do return (← fn st) (← x st).toArray,
      (do return ((← gen).push (← dimension n)).push (← y.run)),rfl,rfl,
      call.arrayArg (n := n) ctx.dims (hx st ctx)⟩
  | callResult _ h =>
    intro P s st ctx
    obtain ⟨name,fn,gen,rfl,rfl,call⟩ := h st ctx
    exact call.finish m.target
  | _ => trivial

theorem expression (laws : ExpressionLaws m) {a b} (d : Derives R (.exp ρ t) a b) :
    Expression m R a b :=
  expressions laws d

end LeanGen.VerifiedCCde.Preservation
