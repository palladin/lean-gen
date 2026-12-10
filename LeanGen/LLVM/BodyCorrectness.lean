import LeanGen.LLVM.ArrayInitialization
import LeanGen.LLVM.NumericPreservation
import LeanGen.LLVM.CountedPreservation
import LeanGen.LLVM.CallPreservation

/-! Fundamental theorem for open kernel bodies, including bodies of higher-order binders. -/

set_option autoImplicit false
namespace LeanGen.LLVM.Preservation
open Lean.IR (VarId)
open Cde (Dim Region Ty)
open CdeTop.Operations (Form Derives)

/-- Every open variable is a live object at its binding site and has an SSA operand.
Procedure symbols receive their contracts in the invocation's environment. -/
structure OpenContext {env : Dim.Env} (R : BodyRelation env) : Prop where
  registers : RegisterBindings R
  live {σ t a b} : R.exp σ t a b → Cde.Live σ t

theorem OpenContext.bind {env : Dim.Env} {R : BodyRelation env} (ctx : OpenContext R)
    {σ t} (x : (Semantics.kernelOperations env).Exp σ t) (v : VarId) (life : Cde.Live σ t) :
    OpenContext (R.bind x (LLVMCde.register v)) where
  registers := by
    intro scope ty a b h
    cases h with
    | here => exact ⟨v,rfl⟩
    | outer old => exact ctx.registers old
  live := by intro scope ty a b h; cases h with | here => exact life | outer old => exact ctx.live old

private theorem OpenContext.localCell {env : Dim.Env} {R : BodyRelation env} (ctx : OpenContext R)
    {σ : Region} {t : Ty} [life : Cde.Live σ t] (p : VarId) :
    OpenContext (R.bind (σ := .local t σ) (t := .ptr t (.local t σ)) (fun _ => .ok Cde.Location.fst) (LLVMCde.register p)) :=
  ctx.bind _ p (.ptr .here (@Cde.Live.weaken σ t t life))

private def PreservesForm {env : Dim.Env} (R : BodyRelation env) :
    (q : Form) → q.denote (Semantics.kernelOperations env) → q.denote LLVMCde.kernelOperations → Prop
  | .exp σ t, a, b => Cde.Live σ t ∧ Expression R a b
  | .stm .., a, b => Statement R a b
  | .init .., a, b => Initializer R a b
  | .proc .., _, _ => True
  | .call σ ps r, a, b => CallPreserved R σ r ps a b

private theorem derive_body {env : Dim.Env} {R : BodyRelation env} {q : Form} {a b} (d : Derives R q a b) :
    OpenContext R → PreservesForm R q a b := by
  induction d with
  | bound h => intro ctx; exact ⟨ctx.live h,Expression.bound ctx.registers h⟩
  | lit v => intro _; exact ⟨.scalar _,Expression.lit v⟩
  | neg _ ih => intro ctx; exact ⟨.scalar _,(ih ctx).2.neg⟩
  | add _ _ l r => intro ctx; exact ⟨.scalar _,(l ctx).2.add (r ctx).2⟩
  | sub _ _ l r => intro ctx; exact ⟨.scalar _,(l ctx).2.sub (r ctx).2⟩
  | mul _ _ l r => intro ctx; exact ⟨.scalar _,(l ctx).2.mul (r ctx).2⟩
  | div _ _ l r => intro ctx; exact ⟨.scalar _,(l ctx).2.div (r ctx).2⟩
  | equal _ _ l r => intro ctx; exact ⟨.bool,(l ctx).2.equal (r ctx).2⟩
  | lt _ _ l r => intro ctx; exact ⟨.bool,(l ctx).2.lt (r ctx).2⟩
  | gt _ _ l r => intro ctx; exact ⟨.bool,(l ctx).2.gt (r ctx).2⟩
  | sizeAdd _ _ _ l r n => intro ctx; exact ⟨.index,(l ctx).2.sizeAdd (r ctx).2 (n ctx).2 _⟩
  | sizeMul _ _ _ l r n => intro ctx; exact ⟨.index,(l ctx).2.sizeMul (r ctx).2 (n ctx).2 _⟩
  | distance _ _ l r => intro ctx; exact ⟨.index,(l ctx).2.distance (r ctx).2⟩
  | indexDiv _ _ l r => intro ctx; exact ⟨.index,(l ctx).2.indexDiv (r ctx).2⟩
  | indexMod _ _ l r => intro ctx; exact ⟨.index,(l ctx).2.indexMod (r ctx).2⟩
  | indexLt _ _ l r => intro ctx; exact ⟨.bool,(l ctx).2.indexLt (r ctx).2⟩
  | indexEq _ _ l r => intro ctx; exact ⟨.bool,(l ctx).2.indexEq (r ctx).2⟩
  | ofByte _ ih => intro ctx; exact ⟨.index,(ih ctx).2.ofByte⟩
  | toUInt64 _ ih => intro ctx; exact ⟨.scalar _,(ih ctx).2.toUInt64⟩
  | convert _ ih => intro ctx; exact ⟨.scalar _,(ih ctx).2.convert _⟩
  | modConst _ ih => intro ctx; exact ⟨.scalar _,(ih ctx).2.modConst _ (by assumption)⟩
  | logAnd _ _ l r => intro ctx; exact ⟨.scalar _,(l ctx).2.logAnd (r ctx).2⟩
  | and _ _ l r => intro ctx; exact ⟨.bool,(l ctx).2.and (r ctx).2⟩
  | or _ _ l r => intro ctx; exact ⟨.bool,(l ctx).2.or (r ctx).2⟩
  | cond _ _ _ p l r => intro ctx; exact ⟨(l ctx).1,(p ctx).2.cond (l ctx).2 (r ctx).2⟩
  | check _ _ p val => intro ctx; exact ⟨(val ctx).1,(p ctx).2.check (val ctx).2⟩
  | dim n => intro _; exact ⟨.index,Expression.dim n⟩
  | fin i => intro _; exact ⟨.fin _,Expression.fin i⟩
  | checkFin _ ih => intro ctx; exact ⟨.fin _,(ih ctx).2.checkFin _⟩
  | arrayGet _ _ arr ix =>
    intro ctx
    obtain ⟨life,object⟩ := arr ctx
    cases life with | array elem => exact ⟨elem,object.arrayGet (ix ctx).2⟩
  | arraySet _ _ _ arr ix x =>
    intro ctx
    exact Statement.store _ (Expression.elementAddr (by assumption) (arr ctx).2 (ix ctx).2) (x ctx).2
  | borrow _ p =>
    intro ctx
    obtain ⟨life,ptr⟩ := p ctx
    cases life with | ptr _ elem => exact ⟨.ptr .here elem,ptr.borrow _⟩
  | load _ p =>
    intro ctx
    obtain ⟨life,ptr⟩ := p ctx
    cases life with | ptr _ elem => exact ⟨elem,ptr.load _⟩
  | store _ _ p x => intro ctx; exact Statement.store _ (p ctx).2 (x ctx).2
  | elementAddr _ _ p ix =>
    intro ctx
    obtain ⟨life,ptr⟩ := p ctx
    cases life with
    | ptr home arr => cases arr with | array elem => exact ⟨.ptr home elem,ptr.elementAddr home (ix ctx).2⟩
  | unit => intro _; exact Statement.unit
  | seq _ _ a b => intro ctx; exact Statement.seq (a ctx) (b ctx)
  | if_ _ _ _ p a b => intro ctx; exact Statement.if_ (p ctx).2 (a ctx) (b ctx)
  | while_ _ _ p a => intro ctx; exact Statement.while_ (p ctx).2 (a ctx)
  | weaken _ ih =>
    intro ctx
    obtain ⟨life,x⟩ := ih ctx
    exact ⟨@Cde.Live.weaken _ _ _ life,x.weaken _⟩
  | ret _ ih => intro ctx; exact Statement.ret (ih ctx).2
  | forFin _ body => intro ctx; exact Statement.forFin _ (fun x v => body (ctx.bind x v (.fin _)))
  | for_ _ _ _ l r body => intro ctx; exact Statement.for_ (l ctx).2 (r ctx).2 (fun x v => body (ctx.bind x v .index))
  | letL _ _ x body => intro ctx; exact Statement.letL (x ctx).2 (fun a v => body (ctx.bind a v (x ctx).1))
  | newRef _ _ x body => intro ctx; exact Statement.newRef (x ctx).2 (fun v => body (ctx.localCell v))
  | initValue _ ih => intro ctx; exact Initializer.value (ih ctx).2
  | initArray _ ih => intro ctx; exact Initializer.array (fun i => ih i ctx)
  | newArray _ _ a body => intro ctx; exact Statement.newArray (a ctx) (fun v => body (ctx.localCell v))
  | procBody | argBase | argArray => intro _; trivial
  | invoke h => intro _; exact call_preserved h
  | baseArg _ _ call value | arrayArg _ _ call value => intro ctx; exact call ctx (value ctx).2
  | callResult _ call => intro ctx; exact ⟨.scalar _,call ctx⟩

/-- Every statement constructed by the kernel API simulates its real native builder
on arbitrary represented inputs. The proof covers every constructor of the open derivation. -/
theorem statement_preserved {env : Dim.Env} {R : BodyRelation env} {σ : Region} {t : Ty} {a b}
    (ctx : OpenContext R) (program : Derives R (.stm σ t) a b) : Statement R a b :=
  derive_body program ctx

end LeanGen.LLVM.Preservation
