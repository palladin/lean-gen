import LeanGen.Kraken.Preservation.Pending

/-! Fundamental lemma for every derivation of the supported final operations. -/

set_option autoImplicit false
namespace LeanGen.AArch64
namespace Preservation

open Cde (Region Ty Dim)
open CdeTop.Operations (Derives)
open AArch64Cde (kernelOperations operand expressionAction statementAction resultAction)

variable {env : Dim.Env} {R S : Relation env} {g : World} {s u z : BuildState} {w : Words}
    {σ : Region} {t : Ty} {d : MachineData}

open CdeTop.Operations (Form)

private theorem more {a : (Semantics.kernelOperations env).Exp σ t} {b : kernelOperations.Exp σ t}
    (h : R.Assumptions S) : R.Assumptions (S.bind a b) where
  exp old := .outer (h.exp old)
  symbol := h.symbol

private theorem under {a : (Semantics.kernelOperations env).Exp σ t} {b : kernelOperations.Exp σ t}
    (h : R.Assumptions S) : (R.bind a b).Assumptions (S.bind a b) :=
  (more h).bind .here

/-- Procedure arguments are handled at entry. Each partially applied call
tracks its remaining parameters and the earlier procedure it will invoke. -/
def Sound (R : Relation env) : (q : Form) → q.denote (Semantics.kernelOperations env) →
    q.denote kernelOperations → Prop
  | .exp _ _, a, b => Expression R a b
  | .stm _ _, a, b => Statement R a b
  | .init _ _, a, b => Initializer R a b
  | .call σ ps r, a, b => Applied R σ ps r a b
  | .proc _ _, a, b => Procedure R a b

private theorem procedure_case {ps : List CdeTop.Param} {r : Cde.Scalar} {a b}
    (d : Derives R (.proc ps r) a b) :
    Derives R (.proc ps r) a b ∧ Sound R (.proc ps r) a b :=
  ⟨d, procedure_entry d⟩

/-- The extra bindings account for saved limits of enclosing counted loops.
Each induction hypothesis works for the concrete operands chosen at runtime. -/
theorem fundamental {q : Form} {a b} (d : Derives R q a b) :
    ∀ {S : Relation env}, R.Assumptions S → Derives S q a b ∧ Sound S q a b := by
  induction d with
  | bound x => intro S h; exact ⟨.bound (h.exp x), Expression.bound (h.exp x)⟩
  | lit v => intro S _; exact ⟨.lit v, Expression.lit v⟩
  | neg _ a =>
    intro S h
    exact ⟨.neg (a h).1,
      Expression.neg (a h).1 (a h).2⟩
  | add _ _ a b =>
    intro S h
    exact ⟨.add (a h).1 (b h).1,
      Expression.add (a h).1 (b h).1 (a h).2 (b h).2⟩
  | sub _ _ a b =>
    intro S h
    exact ⟨.sub (a h).1 (b h).1,
      Expression.sub (a h).1 (b h).1 (a h).2 (b h).2⟩
  | mul _ _ a b =>
    intro S h
    exact ⟨.mul (a h).1 (b h).1,
      Expression.mul (a h).1 (b h).1 (a h).2 (b h).2⟩
  | div _ _ a b =>
    intro S h
    exact ⟨.div (a h).1 (b h).1,
      Expression.div (a h).1 (b h).1 (a h).2 (b h).2⟩
  | equal _ _ a b =>
    intro S h
    exact ⟨.equal (a h).1 (b h).1,
      Expression.equal (a h).1 (b h).1 (a h).2 (b h).2⟩
  | lt _ _ a b =>
    intro S h
    exact ⟨.lt (a h).1 (b h).1,
      Expression.lt (a h).1 (b h).1 (a h).2 (b h).2⟩
  | gt _ _ a b =>
    intro S h
    exact ⟨.gt (a h).1 (b h).1,
      Expression.gt (a h).1 (b h).1 (a h).2 (b h).2⟩
  | sizeAdd _ _ _ a b c =>
    intro S h
    exact ⟨.sizeAdd (a h).1 (b h).1 (c h).1,
      Expression.sizeAdd (a h).1 (b h).1 (c h).1 (a h).2 (b h).2 (c h).2⟩
  | sizeMul _ _ _ a b c =>
    intro S h
    exact ⟨.sizeMul (a h).1 (b h).1 (c h).1,
      Expression.sizeMul (a h).1 (b h).1 (c h).1 (a h).2 (b h).2 (c h).2⟩
  | distance _ _ a b =>
    intro S h
    exact ⟨.distance (a h).1 (b h).1,
      Expression.distance (a h).1 (b h).1 (a h).2 (b h).2⟩
  | indexDiv _ _ a b =>
    intro S h
    exact ⟨.indexDiv (a h).1 (b h).1,
      Expression.indexDiv (a h).1 (b h).1 (a h).2 (b h).2⟩
  | indexMod _ _ a b =>
    intro S h
    exact ⟨.indexMod (a h).1 (b h).1,
      Expression.indexMod (a h).1 (b h).1 (a h).2 (b h).2⟩
  | indexLt _ _ a b =>
    intro S h
    exact ⟨.indexLt (a h).1 (b h).1,
      Expression.indexLt (a h).1 (b h).1 (a h).2 (b h).2⟩
  | indexEq _ _ a b =>
    intro S h
    exact ⟨.indexEq (a h).1 (b h).1,
      Expression.indexEq (a h).1 (b h).1 (a h).2 (b h).2⟩
  | ofByte _ a =>
    intro S h
    exact ⟨.ofByte (a h).1,
      Expression.ofByte (a h).1 (a h).2⟩
  | toUInt64 _ a =>
    intro S h
    exact ⟨.toUInt64 (a h).1,
      Expression.toUInt64 (a h).1 (a h).2⟩
  | convert _ a =>
    intro S h
    exact ⟨.convert (a h).1,
      Expression.convert (a h).1 (a h).2⟩
  | modConst _ a =>
    intro S h
    exact ⟨.modConst (a h).1,
      Expression.modConst (a h).1 (a h).2⟩
  | logAnd _ _ a b =>
    intro S h
    exact ⟨.logAnd (a h).1 (b h).1,
      Expression.logAnd (a h).1 (b h).1 (a h).2 (b h).2⟩
  | and _ _ a b =>
    intro S h
    exact ⟨.and (a h).1 (b h).1,
      Expression.and (a h).1 (b h).1 (a h).2 (b h).2⟩
  | or _ _ a b =>
    intro S h
    exact ⟨.or (a h).1 (b h).1,
      Expression.or (a h).1 (b h).1 (a h).2 (b h).2⟩
  | cond _ _ _ a b c =>
    intro S h
    exact ⟨.cond (a h).1 (b h).1 (c h).1,
      Expression.cond (a h).1 (b h).1 (c h).1 (a h).2 (b h).2 (c h).2⟩
  | check _ _ a b =>
    intro S h
    exact ⟨.check (a h).1 (b h).1,
      Expression.check (a h).1 (b h).1 (a h).2 (b h).2⟩
  | dim n => intro S _; exact ⟨.dim n, Expression.dim n⟩
  | fin i => intro S _; exact ⟨.fin i, Expression.fin i⟩
  | checkFin _ a =>
    intro S h
    exact ⟨.checkFin (a h).1,
      Expression.checkFin (a h).1 (a h).2⟩
  | arrayGet _ _ a b =>
    intro S h
    exact ⟨.arrayGet (a h).1 (b h).1,
      Expression.arrayGet (a h).1 (b h).1 (a h).2 (b h).2⟩
  | arraySet _ _ _ a b c =>
    intro S h
    exact ⟨.arraySet (a h).1 (b h).1 (c h).1,
      Statement.arraySet (a h).1 (b h).1 (c h).1 (a h).2 (b h).2 (c h).2⟩
  | borrow _ a =>
    intro S h
    exact ⟨.borrow (a h).1,
      Expression.borrow (a h).1 (a h).2⟩
  | load _ a =>
    intro S h
    exact ⟨.load (a h).1,
      Expression.load (a h).1 (a h).2⟩
  | store _ _ a b =>
    intro S h
    exact ⟨.store (a h).1 (b h).1,
      Statement.store (a h).1 (b h).1 (a h).2 (b h).2⟩
  | fieldAddr f _ a =>
    intro S h
    exact ⟨.fieldAddr f (a h).1, Expression.fieldAddr f (a h).1 (a h).2⟩
  | elementAddr _ _ a b =>
    intro S h
    exact ⟨.elementAddr (a h).1 (b h).1,
      Expression.elementAddr (a h).1 (b h).1 (a h).2 (b h).2⟩
  | unit => intro S _; exact ⟨.unit, Statement.unit⟩
  | seq _ _ a b =>
    intro S h
    exact ⟨.seq (a h).1 (b h).1,
      Statement.seq (a h).1 (b h).1 (a h).2 (b h).2⟩
  | if_ _ _ _ a b c =>
    intro S h
    exact ⟨.if_ (a h).1 (b h).1 (c h).1,
      Statement.if_ (a h).1 (b h).1 (c h).1 (a h).2 (b h).2 (c h).2⟩
  | while_ _ _ a b =>
    intro S h
    exact ⟨.while_ (a h).1 (b h).1,
      Statement.while_ (a h).1 (b h).1 (a h).2 (b h).2⟩
  | weaken _ a =>
    intro S h
    exact ⟨.weaken (a h).1,
      Expression.weaken (a h).2⟩
  | ret _ a =>
    intro S h
    exact ⟨.ret (a h).1,
      Statement.ret (a h).2⟩
  | forFin _ body =>
    intro S h
    refine ⟨.forFin (fun {_ _} => (body (under h)).1),
      Statement.forFin (fun {_ _} => (body (under h)).1) ?_⟩
    exact fun {_ _} _ _ => (body (more (under h))).2
  | for_ _ _ _ a b body =>
    intro S h
    refine ⟨.for_ (a h).1 (b h).1 (fun {_ _} => (body (under h)).1),
      Statement.for_ (a h).1 (b h).1 (fun {_ _} => (body (under h)).1) (a h).2 (b h).2 ?_⟩
    exact fun {_ _} _ _ => (body (more (under h))).2
  | letL _ _ a body =>
    intro S h
    exact ⟨.letL (a h).1 (fun {_ _} => (body (under h)).1),
      Statement.letL (a h).1 (fun {_ _} => (body (under h)).1) (a h).2 (fun {_ _} => (body (under h)).2)⟩
  | newRef _ _ a body =>
    intro S h
    exact ⟨.newRef (a h).1 (fun {_ _} => (body (under h)).1),
      Statement.newRef (a h).1 (fun {_ _} => (body (under h)).1) (a h).2 (fun {_ _} => (body (under h)).2)⟩
  | initValue _ a =>
    intro S h
    exact ⟨.initValue (a h).1,
      Initializer.value (a h).1 (a h).2⟩
  | initLast _ a =>
    intro S h
    exact ⟨.initLast (a h).1, Initializer.last (a h).2⟩
  | initCons _ _ a b =>
    intro S h
    exact ⟨.initCons (a h).1 (b h).1, Initializer.cons (a h).2 (b h).2⟩
  | initArray _ each =>
    intro S h
    exact ⟨.initArray (fun i => (each i h).1), Initializer.array (fun i => (each i h).2)⟩
  | newStorage _ _ a body =>
    intro S h
    exact ⟨.newStorage (a h).1 (fun {_ _} => (body (under h)).1),
      Statement.newStorage (fun {_ _} => (body (under h)).1) (a h).2 (fun {_ _} => (body (under h)).2)⟩
  | procBody _ a =>
    intro S h
    exact procedure_case (.procBody (a h).1)
  | argBase name _ body =>
    intro S h
    exact procedure_case (.argBase name (fun {_ _} => (body (under h)).1))
  | argArray name _ body =>
    intro S h
    exact procedure_case (.argArray name (fun n {_ _} => (body n (under h)).1))
  | invoke x =>
    intro S h
    exact ⟨.invoke (h.symbol x), Applied.invoke (h.symbol x)⟩
  | baseArg _ _ a b =>
    intro S h
    exact ⟨.baseArg (a h).1 (b h).1,
      Applied.scalar (a h).2 (b h).1 (b h).2⟩
  | arrayArg _ _ a b =>
    intro S h
    exact ⟨.arrayArg (a h).1 (b h).1,
      Applied.array (a h).2 (b h).1 (b h).2⟩
  | callResult _ a =>
    intro S h
    exact ⟨.callResult (a h).1,
      Applied.result (a h).2⟩

theorem statement_sound : StatementSound := by
  intro env R σ t a b d
  exact (fundamental d (S := R) ⟨fun h => h, fun h => h⟩).2

theorem kernel_correct {ps : List CdeTop.Param} {k : Cde.Scalar} (p : CdeTop.Kernel ps k) :
    KernelCorrect p := kernel_correct_of_statement statement_sound p


end Preservation
end LeanGen.AArch64
