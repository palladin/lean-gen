import LeanGen.CdeTop

/-! Source-only uniformity laws for the final object operations and their binders. -/

set_option autoImplicit false

namespace LeanGen.Cde

/-- Related arguments must produce related results, including when a binder supplies
different representations of the same object variable. -/
abbrev RelFun {α β γ δ : Type} (arg : α → β → Prop) (result : γ → δ → Prop)
    (f : α → γ) (g : β → δ) : Prop :=
  ∀ {a b}, arg a b → result (f a) (g b)

local infixr:30 " ⇒ᵣ " => RelFun

structure Relation (A B : Cde) where
  exp (σ : Region) (t : Ty) : A.Exp σ t → B.Exp σ t → Prop
  stm (σ : Region) (t : Ty) : A.Stm σ t → B.Stm σ t → Prop

namespace Relation

variable {A B : Cde}

inductive Initializers (R : Relation A B) (σ : Region) : {t : Ty} →
    Initializer (A.Exp σ) t → Initializer (B.Exp σ) t → Prop
  | value {t : Ty} [ByValue t] {a b} : R.exp σ t a b → Initializers R σ (.value a) (.value b)
  | last {name : String} {t : Ty} [FieldType t] {a b} :
      Initializers R σ (t := t) a b → Initializers R σ (.last (name := name) a) (.last b)
  | cons {name next : String} {t u rest : Ty} [FieldType t] {a b x y} :
      Initializers R σ (t := t) a b → Initializers R σ (t := .member next u rest) x y →
      Initializers R σ (.cons (name := name) a x) (.cons b y)
  | array {t : Ty} {n : Nat} {a : Fin (n+1) → Initializer (A.Exp σ) t}
      {b : Fin (n+1) → Initializer (B.Exp σ) t} :
      (∀ i, Initializers R σ (a i) (b i)) → Initializers R σ (.array a) (.array b)

structure NumLaws (R : Relation A B) (σ : Region) (k : Scalar) : Prop where
  lit (v : k.denote) : R.exp σ (.scalar k) (A.lit v) (B.lit v)
  neg : (R.exp σ (.scalar k) ⇒ᵣ R.exp σ (.scalar k)) A.neg B.neg
  add : (R.exp σ (.scalar k) ⇒ᵣ R.exp σ (.scalar k) ⇒ᵣ R.exp σ (.scalar k)) A.add B.add
  sub : (R.exp σ (.scalar k) ⇒ᵣ R.exp σ (.scalar k) ⇒ᵣ R.exp σ (.scalar k)) A.sub B.sub
  mul : (R.exp σ (.scalar k) ⇒ᵣ R.exp σ (.scalar k) ⇒ᵣ R.exp σ (.scalar k)) A.mul B.mul
  div : (R.exp σ (.scalar k) ⇒ᵣ R.exp σ (.scalar k) ⇒ᵣ R.exp σ (.scalar k)) A.div B.div
  equal : (R.exp σ (.scalar k) ⇒ᵣ R.exp σ (.scalar k) ⇒ᵣ R.exp σ .bool) A.equal B.equal
  lt : (R.exp σ (.scalar k) ⇒ᵣ R.exp σ (.scalar k) ⇒ᵣ R.exp σ .bool) A.lt B.lt
  gt : (R.exp σ (.scalar k) ⇒ᵣ R.exp σ (.scalar k) ⇒ᵣ R.exp σ .bool) A.gt B.gt

structure SizeLaws (R : Relation A B) (σ : Region) : Prop where
  add (policy : SizeOverflow) :
    (R.exp σ .index ⇒ᵣ R.exp σ .index ⇒ᵣ R.exp σ .index ⇒ᵣ R.exp σ .index)
      (fun a b l => A.sizeOps.add a b l policy) (fun a b l => B.sizeOps.add a b l policy)
  distance : (R.exp σ .index ⇒ᵣ R.exp σ .index ⇒ᵣ R.exp σ .index)
    (A.sizeOps (σ := σ)).distance (B.sizeOps (σ := σ)).distance
  mul (policy : SizeOverflow) :
    (R.exp σ .index ⇒ᵣ R.exp σ .index ⇒ᵣ R.exp σ .index ⇒ᵣ R.exp σ .index)
      (fun a b l => A.sizeOps.mul a b l policy) (fun a b l => B.sizeOps.mul a b l policy)
  div : (R.exp σ .index ⇒ᵣ R.exp σ .index ⇒ᵣ R.exp σ .index) A.indexDiv B.indexDiv
  mod : (R.exp σ .index ⇒ᵣ R.exp σ .index ⇒ᵣ R.exp σ .index) A.indexMod B.indexMod
  lt : (R.exp σ .index ⇒ᵣ R.exp σ .index ⇒ᵣ R.exp σ .bool) A.indexLt B.indexLt
  equal : (R.exp σ .index ⇒ᵣ R.exp σ .index ⇒ᵣ R.exp σ .bool) A.indexEq B.indexEq
  ofByte : (R.exp σ .u8 ⇒ᵣ R.exp σ .index) A.byteIndex B.byteIndex
  toUInt64 : (R.exp σ .index ⇒ᵣ R.exp σ .u64) (A.sizeOps (σ := σ)).toUInt64 (B.sizeOps (σ := σ)).toUInt64

/-- Closure under the operations of two final interpreters at each shared object type and
lexical region, including underneath binders. -/
structure Laws (R : Relation A B) : Prop where
  num {σ : Region} (k : Scalar) : NumLaws R σ k
  sizeOps {σ : Region} : SizeLaws R σ
  convert {σ : Region} (s d : Scalar) :
    (R.exp σ (.scalar s) ⇒ᵣ R.exp σ (.scalar d)) (A.convert s d) (B.convert s d)
  mod {σ : Region} {k : IntType} :
    (R.exp σ (.scalar (.int k)) ⇒ᵣ R.exp σ (.scalar (.int k)) ⇒ᵣ R.exp σ (.scalar (.int k)))
      A.mod B.mod
  math {σ : Region} {k : Scalar} [IsFloat k] (op : MathOp) :
    (R.exp σ (.scalar k) ⇒ᵣ R.exp σ (.scalar k) ⇒ᵣ R.exp σ (.scalar k)) (A.math op) (B.math op)
  bitwise {σ : Region} {k : IntType} (op : BitOp k) :
    (R.exp σ (.scalar (.int k)) ⇒ᵣ R.exp σ (.scalar (.int k)) ⇒ᵣ R.exp σ (.scalar (.int k)))
      (A.bitwise op) (B.bitwise op)
  and {σ : Region} : (R.exp σ .bool ⇒ᵣ R.exp σ .bool ⇒ᵣ R.exp σ .bool) A.and B.and
  or {σ : Region} : (R.exp σ .bool ⇒ᵣ R.exp σ .bool ⇒ᵣ R.exp σ .bool) A.or B.or
  cond {σ : Region} {t : Ty} [ByValue t] :
    (R.exp σ .bool ⇒ᵣ R.exp σ t ⇒ᵣ R.exp σ t ⇒ᵣ R.exp σ t) A.cond B.cond
  check {σ : Region} {t : Ty} [ByValue t] :
    (R.exp σ .bool ⇒ᵣ R.exp σ t ⇒ᵣ R.exp σ t) A.check B.check
  dim {σ : Region} (n : Dim) : R.exp σ .index (A.dim n) (B.dim n)
  fin {σ : Region} {n : Nat} (i : Fin n) : R.exp σ (.fin (.fixed n)) (A.fin i) (B.fin i)
  checkFin {σ : Region} (n : Dim) : (R.exp σ .index ⇒ᵣ R.exp σ (.fin n)) (A.checkFin n) (B.checkFin n)
  forFin {σ : Region} (n : Dim) :
    ((R.exp σ (.fin n) ⇒ᵣ R.stm σ .unit) ⇒ᵣ R.stm σ .unit) (A.forFin n) (B.forFin n)
  arrayGet' {σ : Region} {n : Dim} {t : Ty} :
    (R.exp σ (.array n t) ⇒ᵣ R.exp σ (.fin n) ⇒ᵣ R.exp σ t) A.arrayGet' B.arrayGet'
  borrow {σ r : Region} {t : Ty} (path : Suffix r σ) :
    (R.exp σ (.ptr t r) ⇒ᵣ R.exp σ (.ptr t σ)) (@A.borrow _ _ _ path) (@B.borrow _ _ _ path)
  load {σ r : Region} {t : Ty} (path : Suffix r σ) :
    (R.exp σ (.ptr t r) ⇒ᵣ R.exp σ t) (@A.load _ _ _ path) (@B.load _ _ _ path)
  store {σ r : Region} {t : Ty} [ByValue t] (path : Suffix r σ) :
    (R.exp σ (.ptr t r) ⇒ᵣ R.exp σ t ⇒ᵣ R.stm σ .unit) (@A.store _ _ _ path _) (@B.store _ _ _ path _)
  fieldAddr {σ : Region} {s t : Ty} {r : Region} (f : Field s t) :
    (R.exp σ (.ptr s r) ⇒ᵣ R.exp σ (.ptr t r)) (fun p => A.fieldAddr p f) (fun p => B.fieldAddr p f)
  elementAddr {σ : Region} {n : Dim} {t : Ty} {r : Region} :
    (R.exp σ (.ptr (.array n t) r) ⇒ᵣ R.exp σ (.fin n) ⇒ᵣ R.exp σ (.ptr t r)) A.elementAddr B.elementAddr
  unit {σ : Region} : R.stm σ .unit A.unit B.unit
  seq {σ : Region} {t : Ty} : (R.stm σ .unit ⇒ᵣ R.stm σ t ⇒ᵣ R.stm σ t) A.seq B.seq
  if_ {σ : Region} : (R.exp σ .bool ⇒ᵣ R.stm σ .unit ⇒ᵣ R.stm σ .unit ⇒ᵣ R.stm σ .unit) A.if_ B.if_
  letL {σ : Region} {t u : Ty} [ByValue t] :
    (R.exp σ t ⇒ᵣ (R.exp σ t ⇒ᵣ R.stm σ u) ⇒ᵣ R.stm σ u) A.letL B.letL
  newRef {σ : Region} {t u : Ty} [ByValue t] [Live σ t] [Live σ u] :
    let inner := Region.local t σ
    (R.exp σ t ⇒ᵣ (R.exp inner (.ptr t inner) ⇒ᵣ R.stm inner u) ⇒ᵣ R.stm σ u) A.newRef B.newRef
  newStorage {σ : Region} {t u : Ty} [IsBase t] [Live σ t] [Live σ u] :
    let inner := Region.local t σ
    (Initializers R σ ⇒ᵣ (R.exp inner (.ptr t inner) ⇒ᵣ R.stm inner u) ⇒ᵣ R.stm σ u)
      (A.newStorage (t := t)) (B.newStorage (t := t))
  weaken {σ : Region} {cell t : Ty} : (R.exp σ t ⇒ᵣ R.exp (.local cell σ) t) A.weaken B.weaken
  for_ {σ : Region} : (R.exp σ .index ⇒ᵣ R.exp σ .index ⇒ᵣ
    (R.exp σ .index ⇒ᵣ R.stm σ .unit) ⇒ᵣ R.stm σ .unit) A.for_ B.for_
  while_ {σ : Region} : (R.exp σ .bool ⇒ᵣ R.stm σ .unit ⇒ᵣ R.stm σ .unit) A.while_ B.while_
  ret {σ : Region} {t : Ty} [ByValue t] : (R.exp σ t ⇒ᵣ R.stm σ t) A.ret B.ret

end Relation
end LeanGen.Cde

namespace LeanGen.CdeTop

local infixr:30 " ⇒ᵣ " => Cde.RelFun

structure Operations.Relation (A B : Operations) extends Cde.Relation A.toCde B.toCde where
  proc (ps : List Param) (r : Cde.Scalar) : A.Proc ps r → B.Proc ps r → Prop
  symbol (ps : List Param) (r : Cde.Scalar) : A.Symbol ps r → B.Symbol ps r → Prop

namespace Operations.Relation
variable {A B : Operations}

def calls (R : Relation A B) (σ : Cde.Region) (r : Cde.Scalar) :
    (ps : List Param) → Call (A.Exp σ) r ps → Call (B.Exp σ) r ps → Prop
  | [], a, b => R.exp σ (.scalar r) a b
  | .base k :: rest, a, b => ∀ ⦃x y⦄, R.exp σ (.scalar k) x y → calls R σ r rest (a x) (b y)
  | .array k :: rest, a, b => ∀ {n : Cde.Dim} ⦃x y⦄, R.exp σ (.array n (.scalar k)) x y →
      calls R σ r rest (a x) (b y)

structure Laws (R : Relation A B) : Prop extends Cde.Relation.Laws R.toRelation where
  procBody {r : Cde.Scalar} : (R.stm .empty (.scalar r) ⇒ᵣ R.proc [] r) A.procBody B.procBody
  argBase {k r : Cde.Scalar} {ps : List Param} (hint : String) :
    ((R.exp .empty (.scalar k) ⇒ᵣ R.proc ps r) ⇒ᵣ R.proc (.base k :: ps) r) (A.argBase hint) (B.argBase hint)
  argArray {k r : Cde.Scalar} {ps : List Param} (hint : String)
      {a : {n : Cde.Dim} → A.Exp .empty (.array n (.scalar k)) → A.Proc ps r}
      {b : {n : Cde.Dim} → B.Exp .empty (.array n (.scalar k)) → B.Proc ps r} :
    (∀ n, (R.exp .empty (.array n (.scalar k)) ⇒ᵣ R.proc ps r) (@a n) (@b n)) →
      R.proc (.array k :: ps) r (A.argArray .read hint @a) (B.argArray .read hint @b)
  call {σ : Cde.Region} {ps : List Param} {r : Cde.Scalar} {a b} : R.symbol ps r a b →
    R.calls σ r ps (A.call a) (B.call b)

end Operations.Relation

structure Relation (A B : CdeTop) extends operations : Operations.Relation A.toOperations B.toOperations where
  mod {α β : Type} : (α → β → Prop) → A.Module α → B.Module β → Prop

namespace Relation
variable {A B : CdeTop}

def ref (R : Relation A B) {ps : List Param} {r : Cde.Scalar} (a : Ref A ps r) (b : Ref B ps r) : Prop :=
  a.name = b.name ∧ R.symbol ps r a.symbol b.symbol

structure Laws (R : Relation A B) : Prop extends operations : R.operations.Laws where
  define {ps : List Param} {r : Cde.Scalar} (name : String) :
    (R.proc ps r ⇒ᵣ R.mod R.ref) (A.define name) (B.define name)
  pure {α β : Type} {S : α → β → Prop} : (S ⇒ᵣ R.mod S) Pure.pure Pure.pure
  bind {α β γ δ : Type} {S : α → β → Prop} {T : γ → δ → Prop} :
    (R.mod S ⇒ᵣ (S ⇒ᵣ R.mod T) ⇒ᵣ R.mod T) Bind.bind Bind.bind

end Relation

/-- A standalone procedure is uniform when related interpretations of the public object
operations yield related procedures, including underneath every binder. -/
def Uniform {ps : List Param} {r : Cde.Scalar} (body : (C : CdeTop) → C.Proc ps r) : Prop :=
  ∀ (A B : CdeTop) (R : Relation A B), R.Laws → R.proc ps r (body A) (body B)

/-- The result relation specifies how the chosen exports correspond in the two modules. -/
def UniformModule {Exports : CdeTop → Type}
    (exports : (A B : CdeTop) → Relation A B → Exports A → Exports B → Prop)
    (program : (C : CdeTop) → C.Module (Exports C)) : Prop :=
  ∀ (A B : CdeTop) (R : Relation A B), R.Laws → R.mod (exports A B R) (program A) (program B)

end LeanGen.CdeTop
