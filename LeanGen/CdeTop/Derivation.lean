import LeanGen.Cde.Relation

/-! Operation-by-operation derivations for final kernels. The evidence lives in Prop.
Both backends still interpret the original Lean function directly. -/

set_option autoImplicit false

namespace LeanGen.CdeTop.Operations
open Cde (Region Ty Scalar Dim ByValue Live Initializer)

inductive Form where
  | exp (scope : Region) (type : Ty)
  | stm (scope : Region) (type : Ty)
  | init (scope : Region) (type : Ty)
  | proc (params : List Param) (result : Scalar)
  | call (scope : Region) (params : List Param) (result : Scalar)

abbrev Form.denote (C : Operations) : Form → Type
  | .exp σ t => C.Exp σ t
  | .stm σ t => C.Stm σ t
  | .init σ t => Initializer (C.Exp σ) t
  | .proc ps r => C.Proc ps r
  | .call σ ps r => Call (C.Exp σ) r ps

variable {A B : Operations}

/-- A binder introduces exactly one typed pair of operands. Older pairs remain in scope. -/
inductive Binding (R : Relation A B) {σ : Region} {t : Ty} (x : A.Exp σ t) (y : B.Exp σ t) :
    (scope : Region) → (type : Ty) → A.Exp scope type → B.Exp scope type → Prop where
  | here : Binding R x y σ t x y
  | outer {scope type a b} : R.exp scope type a b → Binding R x y scope type a b

/-- Extend the variable assumptions for the body of a higher-order binder. -/
def Relation.bind {σ : Region} {t : Ty} (R : Relation A B) (x : A.Exp σ t) (y : B.Exp σ t) : Relation A B :=
  { R with exp := Binding R x y }

/-- Two constructions use corresponding operands and the same object operations. A binder extends the
current assumptions with the actual pair supplied to its body. No closure laws or execution
results are assumed when constructing a derivation. -/
inductive Derives : (R : Relation A B) → (q : Form) → q.denote A → q.denote B → Prop where
  | bound {R : Relation A B} {σ t a b} : R.exp σ t a b → Derives R (.exp σ t) a b
  | lit {R : Relation A B} {σ : Region} {k : Scalar} (v : k.denote) :
      Derives R (.exp σ (.scalar k)) (A.lit v) (B.lit v)
  | neg {R : Relation A B} {σ : Region} {k : Scalar} {a x} :
      Derives R (.exp σ (.scalar k)) a x →
      Derives R (.exp σ (.scalar k)) (A.neg a) (B.neg x)
  | add {R : Relation A B} {σ : Region} {k : Scalar} {a x b y} :
      Derives R (.exp σ (.scalar k)) a x →
      Derives R (.exp σ (.scalar k)) b y →
      Derives R (.exp σ (.scalar k)) (A.add a b) (B.add x y)
  | sub {R : Relation A B} {σ : Region} {k : Scalar} {a x b y} :
      Derives R (.exp σ (.scalar k)) a x →
      Derives R (.exp σ (.scalar k)) b y →
      Derives R (.exp σ (.scalar k)) (A.sub a b) (B.sub x y)
  | mul {R : Relation A B} {σ : Region} {k : Scalar} {a x b y} :
      Derives R (.exp σ (.scalar k)) a x →
      Derives R (.exp σ (.scalar k)) b y →
      Derives R (.exp σ (.scalar k)) (A.mul a b) (B.mul x y)
  | div {R : Relation A B} {σ : Region} {k : Scalar} {a x b y} :
      Derives R (.exp σ (.scalar k)) a x →
      Derives R (.exp σ (.scalar k)) b y →
      Derives R (.exp σ (.scalar k)) (A.div a b) (B.div x y)
  | equal {R : Relation A B} {σ : Region} {k : Scalar} {a x b y} :
      Derives R (.exp σ (.scalar k)) a x →
      Derives R (.exp σ (.scalar k)) b y →
      Derives R (.exp σ .bool) (A.equal a b) (B.equal x y)
  | lt {R : Relation A B} {σ : Region} {k : Scalar} {a x b y} :
      Derives R (.exp σ (.scalar k)) a x →
      Derives R (.exp σ (.scalar k)) b y →
      Derives R (.exp σ .bool) (A.lt a b) (B.lt x y)
  | gt {R : Relation A B} {σ : Region} {k : Scalar} {a x b y} :
      Derives R (.exp σ (.scalar k)) a x →
      Derives R (.exp σ (.scalar k)) b y →
      Derives R (.exp σ .bool) (A.gt a b) (B.gt x y)
  | sizeAdd {R : Relation A B} {σ : Region} {policy : Cde.SizeOverflow} {a x b y c z} :
      Derives R (.exp σ .index) a x →
      Derives R (.exp σ .index) b y →
      Derives R (.exp σ .index) c z →
      Derives R (.exp σ .index) (A.sizeOps.add a b c policy) (B.sizeOps.add x y z policy)
  | sizeMul {R : Relation A B} {σ : Region} {policy : Cde.SizeOverflow} {a x b y c z} :
      Derives R (.exp σ .index) a x →
      Derives R (.exp σ .index) b y →
      Derives R (.exp σ .index) c z →
      Derives R (.exp σ .index) (A.sizeOps.mul a b c policy) (B.sizeOps.mul x y z policy)
  | distance {R : Relation A B} {σ : Region} {a x b y} :
      Derives R (.exp σ .index) a x →
      Derives R (.exp σ .index) b y →
      Derives R (.exp σ .index) (A.sizeOps.distance a b) (B.sizeOps.distance x y)
  | indexDiv {R : Relation A B} {σ : Region} {a x b y} :
      Derives R (.exp σ .index) a x →
      Derives R (.exp σ .index) b y →
      Derives R (.exp σ .index) (A.sizeOps.div a b) (B.sizeOps.div x y)
  | indexMod {R : Relation A B} {σ : Region} {a x b y} :
      Derives R (.exp σ .index) a x →
      Derives R (.exp σ .index) b y →
      Derives R (.exp σ .index) (A.sizeOps.mod a b) (B.sizeOps.mod x y)
  | indexLt {R : Relation A B} {σ : Region} {a x b y} :
      Derives R (.exp σ .index) a x →
      Derives R (.exp σ .index) b y →
      Derives R (.exp σ .bool) (A.sizeOps.lt a b) (B.sizeOps.lt x y)
  | indexEq {R : Relation A B} {σ : Region} {a x b y} :
      Derives R (.exp σ .index) a x →
      Derives R (.exp σ .index) b y →
      Derives R (.exp σ .bool) (A.sizeOps.equal a b) (B.sizeOps.equal x y)
  | ofByte {R : Relation A B} {σ : Region} {a x} :
      Derives R (.exp σ .u8) a x →
      Derives R (.exp σ .index) (A.sizeOps.ofByte a) (B.sizeOps.ofByte x)
  | toUInt64 {R : Relation A B} {σ : Region} {a x} :
      Derives R (.exp σ .index) a x →
      Derives R (.exp σ .u64) (A.sizeOps.toUInt64 a) (B.sizeOps.toUInt64 x)
  | convert {R : Relation A B} {σ : Region} {src dst : Scalar} {a x} :
      Derives R (.exp σ (.scalar src)) a x →
      Derives R (.exp σ (.scalar dst)) (A.convert src dst a) (B.convert src dst x)
  | mod {R : Relation A B} {σ : Region} {k : Cde.IntType} {a x b y} :
      Derives R (.exp σ (.scalar (.int k))) a x →
      Derives R (.exp σ (.scalar (.int k))) b y →
      Derives R (.exp σ (.scalar (.int k))) (A.mod a b) (B.mod x y)
  | math {R : Relation A B} {σ : Region} {k : Scalar} [Cde.IsFloat k] {op : Cde.MathOp} {a x b y} :
      Derives R (.exp σ (.scalar k)) a x →
      Derives R (.exp σ (.scalar k)) b y →
      Derives R (.exp σ (.scalar k)) (A.math op a b) (B.math op x y)
  | bitwise {R : Relation A B} {σ : Region} {k : Cde.IntType} {op : Cde.BitOp k} {a x b y} :
      Derives R (.exp σ (.scalar (.int k))) a x →
      Derives R (.exp σ (.scalar (.int k))) b y →
      Derives R (.exp σ (.scalar (.int k))) (A.bitwise op a b) (B.bitwise op x y)
  | and {R : Relation A B} {σ : Region} {a x b y} :
      Derives R (.exp σ .bool) a x →
      Derives R (.exp σ .bool) b y →
      Derives R (.exp σ .bool) (A.and a b) (B.and x y)
  | or {R : Relation A B} {σ : Region} {a x b y} :
      Derives R (.exp σ .bool) a x →
      Derives R (.exp σ .bool) b y →
      Derives R (.exp σ .bool) (A.or a b) (B.or x y)
  | cond {R : Relation A B} {σ : Region} {t : Ty} [ByValue t] {a x b y c z} :
      Derives R (.exp σ .bool) a x →
      Derives R (.exp σ t) b y →
      Derives R (.exp σ t) c z →
      Derives R (.exp σ t) (A.cond a b c) (B.cond x y z)
  | check {R : Relation A B} {σ : Region} {t : Ty} [ByValue t] {a x b y} :
      Derives R (.exp σ .bool) a x →
      Derives R (.exp σ t) b y →
      Derives R (.exp σ t) (A.check a b) (B.check x y)
  | dim {R : Relation A B} {σ : Region} (n : Dim) : Derives R (.exp σ .index) (A.dim n) (B.dim n)
  | fin {R : Relation A B} {σ : Region} {n : Nat} (i : Fin n) : Derives R (.exp σ (.fin (.fixed n))) (A.fin i) (B.fin i)
  | checkFin {R : Relation A B} {σ : Region} {n : Dim} {a x} :
      Derives R (.exp σ .index) a x →
      Derives R (.exp σ (.fin n)) (A.checkFin n a) (B.checkFin n x)
  | arrayGet {R : Relation A B} {σ : Region} {n : Dim} {t : Ty} {a x b y} :
      Derives R (.exp σ (.array n t)) a x →
      Derives R (.exp σ (.fin n)) b y →
      Derives R (.exp σ t) (A.arrayGet' a b) (B.arrayGet' x y)
  | borrow {R : Relation A B} {σ : Region} {r : Region} {t : Ty} {path : Cde.Suffix r σ} {a x} :
      Derives R (.exp σ (.ptr t r)) a x →
      Derives R (.exp σ (.ptr t σ)) (@A.borrow _ _ _ path a) (@B.borrow _ _ _ path x)
  | load {R : Relation A B} {σ : Region} {r : Region} {t : Ty} {path : Cde.Suffix r σ} {a x} :
      Derives R (.exp σ (.ptr t r)) a x →
      Derives R (.exp σ t) (@A.load _ _ _ path a) (@B.load _ _ _ path x)
  | store {R : Relation A B} {σ : Region} {r : Region} {t : Ty} [ByValue t] {path : Cde.Suffix r σ} {a x b y} :
      Derives R (.exp σ (.ptr t r)) a x →
      Derives R (.exp σ t) b y →
      Derives R (.stm σ .unit) (@A.store _ _ _ path _ a b) (@B.store _ _ _ path _ x y)
  | fieldAddr {R : Relation A B} {σ r : Region} {s t : Ty} (f : Cde.Field s t) {a b} :
      Derives R (.exp σ (.ptr s r)) a b →
      Derives R (.exp σ (.ptr t r)) (A.fieldAddr a f) (B.fieldAddr b f)
  | elementAddr {R : Relation A B} {σ : Region} {r : Region} {n : Dim} {t : Ty} {a x b y} :
      Derives R (.exp σ (.ptr (.array n t) r)) a x →
      Derives R (.exp σ (.fin n)) b y →
      Derives R (.exp σ (.ptr t r)) (A.elementAddr a b) (B.elementAddr x y)
  | unit {R : Relation A B} {σ : Region} : Derives R (.stm σ .unit) A.unit B.unit
  | seq {R : Relation A B} {σ : Region} {t : Ty} {a x b y} :
      Derives R (.stm σ .unit) a x →
      Derives R (.stm σ t) b y →
      Derives R (.stm σ t) (A.seq a b) (B.seq x y)
  | if_ {R : Relation A B} {σ : Region} {a x b y c z} :
      Derives R (.exp σ .bool) a x →
      Derives R (.stm σ .unit) b y →
      Derives R (.stm σ .unit) c z →
      Derives R (.stm σ .unit) (A.if_ a b c) (B.if_ x y z)
  | while_ {R : Relation A B} {σ : Region} {a x b y} :
      Derives R (.exp σ .bool) a x →
      Derives R (.stm σ .unit) b y →
      Derives R (.stm σ .unit) (A.while_ a b) (B.while_ x y)
  | weaken {R : Relation A B} {σ : Region} {cell t : Ty} {a x} :
      Derives R (.exp σ t) a x →
      Derives R (.exp (.local cell σ) t) (A.weaken a) (B.weaken x)
  | ret {R : Relation A B} {σ : Region} {t : Ty} [ByValue t] {a x} :
      Derives R (.exp σ t) a x →
      Derives R (.stm σ t) (A.ret a) (B.ret x)
  | forFin {R : Relation A B} {σ : Region} {n : Dim} {f g} :
      (∀ {x : A.Exp σ (.fin n)} {y : B.Exp σ (.fin n)}, Derives (R.bind x y) (.stm σ .unit) (f x) (g y)) →
      Derives R (.stm σ .unit) (A.forFin n f) (B.forFin n g)
  | for_ {R : Relation A B} {σ : Region} {a b x y f g} :
      Derives R (.exp σ .index) a x → Derives R (.exp σ .index) b y →
      (∀ {i : A.Exp σ .index} {j : B.Exp σ .index}, Derives (R.bind i j) (.stm σ .unit) (f i) (g j)) →
      Derives R (.stm σ .unit) (A.for_ a b f) (B.for_ x y g)
  | letL {R : Relation A B} {σ : Region} {t u : Ty} [ByValue t] {a b f g} :
      Derives R (.exp σ t) a b →
      (∀ {x : A.Exp σ t} {y : B.Exp σ t}, Derives (R.bind x y) (.stm σ u) (f x) (g y)) →
      Derives R (.stm σ u) (A.letL a f) (B.letL b g)
  | newRef {R : Relation A B} {σ : Region} {t u : Ty} [ByValue t] [Live σ t] [Live σ u] {a b f g} :
      Derives R (.exp σ t) a b →
      (∀ {x : A.Exp (.local t σ) (.ptr t (.local t σ))} {y}, Derives (R.bind x y) (.stm (.local t σ) u) (f x) (g y)) →
      Derives R (.stm σ u) (A.newRef a f) (B.newRef b g)
  | initLast {R : Relation A B} {σ : Region} {name : String} {t : Ty} [Cde.FieldType t] {a b} :
      Derives R (.init σ t) a b →
      Derives R (.init σ (.member name t .recordEnd)) (.last a) (.last b)
  | initCons {R : Relation A B} {σ : Region} {name next : String} {t u rest : Ty} [Cde.FieldType t] {a b x y} :
      Derives R (.init σ t) a b → Derives R (.init σ (.member next u rest)) x y →
      Derives R (.init σ (.member name t (.member next u rest))) (.cons a x) (.cons b y)
  | initValue {R : Relation A B} {σ : Region} {t : Ty} [ByValue t] {a b} :
      Derives R (.exp σ t) a b → Derives R (.init σ t) (.value a) (.value b)
  | initArray {R : Relation A B} {σ : Region} {t : Ty} {n : Nat} {a b} :
      (∀ i : Fin (n+1), Derives R (.init σ t) (a i) (b i)) →
      Derives R (.init σ (.array (.fixed (n+1)) t)) (.array a) (.array b)
  | newStorage {R : Relation A B} {σ : Region} {t u : Ty} [Cde.IsBase t]
      [Live σ t] [Live σ u] {a b f g} :
      Derives R (.init σ t) a b →
      (∀ {x : A.Exp (.local t σ) (.ptr t (.local t σ))} {y},
        Derives (R.bind x y) (.stm (.local t σ) u) (f x) (g y)) →
      Derives R (.stm σ u) (A.newStorage a f) (B.newStorage b g)
  | procBody {R : Relation A B} {r : Scalar} {a b} :
      Derives R (.stm .empty (.scalar r)) a b → Derives R (.proc [] r) (A.procBody a) (B.procBody b)
  | argBase {R : Relation A B} {k r : Scalar} {ps : List Param} {f g} (hint : String) :
      (∀ {x : A.Exp .empty (.scalar k)} {y}, Derives (R.bind x y) (.proc ps r) (f x) (g y)) →
      Derives R (.proc (.base k :: ps) r) (A.argBase hint f) (B.argBase hint g)
  | argArray {R : Relation A B} {k r : Scalar} {ps : List Param} (hint : String)
      {f : {n : Dim} → A.Exp .empty (.array n (.scalar k)) → A.Proc ps r}
      {g : {n : Dim} → B.Exp .empty (.array n (.scalar k)) → B.Proc ps r} :
      (∀ n {x : A.Exp .empty (.array n (.scalar k))} {y}, Derives (R.bind x y) (.proc ps r) (@f n x) (@g n y)) →
      Derives R (.proc (.array k :: ps) r) (A.argArray .read hint @f) (B.argArray .read hint @g)
  | invoke {R : Relation A B} {σ : Region} {ps : List Param} {r : Scalar} {a b} :
      R.symbol ps r a b → Derives R (.call σ ps r) (A.call a) (B.call b)
  | baseArg {R : Relation A B} {σ : Region} {k r : Scalar} {ps : List Param} {f g x y} :
      Derives R (.call σ (.base k :: ps) r) f g → Derives R (.exp σ (.scalar k)) x y →
      Derives R (.call σ ps r) (f x) (g y)
  | arrayArg {R : Relation A B} {σ : Region} {n : Dim} {k r : Scalar} {ps : List Param}
      {f : Call (A.Exp σ) r (.array k :: ps)} {g : Call (B.Exp σ) r (.array k :: ps)} {x y} :
      Derives R (.call σ (.array k :: ps) r) (@f) (@g) → Derives R (.exp σ (.array n (.scalar k))) x y →
      Derives R (.call σ ps r) (@f n x) (@g n y)
  | callResult {R : Relation A B} {σ : Region} {r : Scalar} {a b} :
      Derives R (.call σ [] r) a b → Derives R (.exp σ (.scalar r)) a b

-- A generic kernel may leave the width and signedness unknown until it is
-- instantiated. Discharge the shift helpers' compile-time branches once here.
section
variable {R : Relation A B} {σ : Region} {k : Cde.IntType} {a x b y}
    (left : Derives R (.exp σ (.scalar (.int k))) a x)
    (right : Derives R (.exp σ (.scalar (.int k))) b y)
include left right

theorem Derives.shift_left :
    Derives R (.exp σ (.scalar (.int k))) (A.shiftLeft a b) (B.shiftLeft x y) := by
  cases k <;> repeat' first | assumption | apply Derives.convert | apply Derives.bitwise | apply Derives.lit

theorem Derives.shift_right :
    Derives R (.exp σ (.scalar (.int k))) (A.shiftRight a b) (B.shiftRight x y) := by
  cases k <;> repeat' first | assumption | apply Derives.convert | apply Derives.bitwise | apply Derives.lit

end

/-- The lookup tree uses only a literal per leaf and index comparisons at
the internal nodes, even when the table contents are parameters of the generator. -/
theorem Derives.static_get {R : Relation A B} {σ : Region} {k : Scalar} {n : Nat}
    {xs : Cde.StaticArray k n} {a x} (idx : Derives R (.exp σ .index) a x) :
    Derives R (.exp σ (.scalar k)) (A.staticGet xs a) (B.staticGet xs x) := by
  apply Derives.check (.indexLt idx (.dim _))
  suffices ∀ lo hi, Derives R (.exp σ (.scalar k))
      (xs.select A.toCde a lo hi) (xs.select B.toCde x lo hi) from this 0 n
  intro lo hi
  induction lo, hi using Cde.StaticArray.select.induct with
  | case1 lo hi h mid left right =>
    rw [Cde.StaticArray.select.eq_1, Cde.StaticArray.select.eq_1 (C := B.toCde),
      ite_eq_left h, ite_eq_left h]
    exact .cond (.indexLt idx (.dim _)) left right
  | case2 lo hi h =>
    rw [Cde.StaticArray.select.eq_1, Cde.StaticArray.select.eq_1 (C := B.toCde),
      ite_eq_right h, ite_eq_right h]
    exact .lit _

def Form.Related (R : Relation A B) : (q : Form) → q.denote A → q.denote B → Prop
  | .exp σ t => R.exp σ t
  | .stm σ t => R.stm σ t
  | .init σ t => R.toRelation.Initializers σ (t := t)
  | .proc ps r => R.proc ps r
  | .call σ ps r => R.calls σ r ps

/-- Interpret the variable and symbol assumptions in a semantic relation. The expression
and statement cases below are then free to use different machine environments at each binder. -/
structure Relation.Assumptions (R S : Relation A B) : Prop where
  exp {σ t x y} : R.exp σ t x y → S.exp σ t x y
  symbol {ps r x y} : R.symbol ps r x y → S.symbol ps r x y

theorem Relation.Assumptions.bind {R S : Relation A B} (h : R.Assumptions S)
    {σ t} {x : A.Exp σ t} {y : B.Exp σ t} (v : S.exp σ t x y) : (R.bind x y).Assumptions S where
  exp := by intro scope type a b arg; cases arg with | here => exact v | outer old => exact h.exp old
  symbol := h.symbol

theorem Derives.interpret {R S : Relation A B} (ops : S.Laws) {q : Form} {a b}
    (h : Derives R q a b) : R.Assumptions S → Form.Related S q a b := by
  induction h with
  | bound h => intro ctx; exact ctx.exp h
  | lit v => intro ctx; exact (ops.num _).lit v
  | neg _ ha => intro ctx; exact (ops.num _).neg (ha ctx)
  | add _ _ ha hb => intro ctx; exact (ops.num _).add (ha ctx) (hb ctx)
  | sub _ _ ha hb => intro ctx; exact (ops.num _).sub (ha ctx) (hb ctx)
  | mul _ _ ha hb => intro ctx; exact (ops.num _).mul (ha ctx) (hb ctx)
  | div _ _ ha hb => intro ctx; exact (ops.num _).div (ha ctx) (hb ctx)
  | equal _ _ ha hb => intro ctx; exact (ops.num _).equal (ha ctx) (hb ctx)
  | lt _ _ ha hb => intro ctx; exact (ops.num _).lt (ha ctx) (hb ctx)
  | gt _ _ ha hb => intro ctx; exact (ops.num _).gt (ha ctx) (hb ctx)
  | sizeAdd _ _ _ ha hb hc => intro ctx; exact ops.sizeOps.add _ (ha ctx) (hb ctx) (hc ctx)
  | sizeMul _ _ _ ha hb hc => intro ctx; exact ops.sizeOps.mul _ (ha ctx) (hb ctx) (hc ctx)
  | distance _ _ ha hb => intro ctx; exact ops.sizeOps.distance (ha ctx) (hb ctx)
  | indexDiv _ _ ha hb => intro ctx; exact ops.sizeOps.div (ha ctx) (hb ctx)
  | indexMod _ _ ha hb => intro ctx; exact ops.sizeOps.mod (ha ctx) (hb ctx)
  | indexLt _ _ ha hb => intro ctx; exact ops.sizeOps.lt (ha ctx) (hb ctx)
  | indexEq _ _ ha hb => intro ctx; exact ops.sizeOps.equal (ha ctx) (hb ctx)
  | ofByte _ ha => intro ctx; exact ops.sizeOps.ofByte (ha ctx)
  | toUInt64 _ ha => intro ctx; exact ops.sizeOps.toUInt64 (ha ctx)
  | convert _ ha => intro ctx; exact ops.convert _ _ (ha ctx)
  | mod _ _ ha hb => intro ctx; exact ops.mod (ha ctx) (hb ctx)
  | math _ _ ha hb => intro ctx; exact ops.math _ (ha ctx) (hb ctx)
  | bitwise _ _ ha hb => intro ctx; exact ops.bitwise _ (ha ctx) (hb ctx)
  | and _ _ ha hb => intro ctx; exact ops.and (ha ctx) (hb ctx)
  | or _ _ ha hb => intro ctx; exact ops.or (ha ctx) (hb ctx)
  | cond _ _ _ ha hb hc => intro ctx; exact ops.cond (ha ctx) (hb ctx) (hc ctx)
  | check _ _ ha hb => intro ctx; exact ops.check (ha ctx) (hb ctx)
  | checkFin _ ha => intro ctx; exact ops.checkFin _ (ha ctx)
  | arrayGet _ _ ha hb => intro ctx; exact ops.arrayGet' (ha ctx) (hb ctx)
  | borrow _ ha => intro ctx; exact ops.borrow _ (ha ctx)
  | load _ ha => intro ctx; exact ops.load _ (ha ctx)
  | store _ _ ha hb => intro ctx; exact ops.store _ (ha ctx) (hb ctx)
  | fieldAddr f _ ih => intro ctx; exact ops.fieldAddr f (ih ctx)
  | elementAddr _ _ ha hb => intro ctx; exact ops.elementAddr (ha ctx) (hb ctx)
  | seq _ _ ha hb => intro ctx; exact ops.seq (ha ctx) (hb ctx)
  | if_ _ _ _ ha hb hc => intro ctx; exact ops.if_ (ha ctx) (hb ctx) (hc ctx)
  | while_ _ _ ha hb => intro ctx; exact ops.while_ (ha ctx) (hb ctx)
  | weaken _ ha => intro ctx; exact ops.weaken (ha ctx)
  | ret _ ha => intro ctx; exact ops.ret (ha ctx)
  | dim n => intro ctx; exact ops.dim n
  | fin i => intro ctx; exact ops.fin i
  | unit => intro ctx; exact ops.unit
  | forFin _ ih => intro ctx; exact ops.forFin _ (fun related => ih (ctx.bind related))
  | for_ _ _ _ ha hb ih => intro ctx; exact ops.for_ (ha ctx) (hb ctx) (fun related => ih (ctx.bind related))
  | letL _ _ ha ih => intro ctx; exact ops.letL (ha ctx) (fun related => ih (ctx.bind related))
  | newRef _ _ ha ih => intro ctx; exact ops.newRef (ha ctx) (fun related => ih (ctx.bind related))
  | initValue _ ih => intro ctx; exact .value (ih ctx)
  | initLast _ ih => intro ctx; exact .last (ih ctx)
  | initCons _ _ ih jh => intro ctx; exact .cons (ih ctx) (jh ctx)
  | initArray _ ih => intro ctx; exact .array (fun i => ih i ctx)
  | newStorage _ _ ha ih => intro ctx; exact ops.newStorage (ha ctx) (fun related => ih (ctx.bind related))
  | procBody _ ih => intro ctx; exact ops.procBody (ih ctx)
  | argBase hint _ ih => intro ctx; exact ops.argBase hint (fun related => ih (ctx.bind related))
  | argArray hint _ ih => intro ctx; exact ops.argArray hint (fun n {_ _} related => ih n (ctx.bind related))
  | invoke h => intro ctx; exact ops.call (ctx.symbol h)
  | baseArg _ _ hf hx => intro ctx; exact (hf ctx) (hx ctx)
  | arrayArg _ _ hf hx => intro ctx; exact (hf ctx) (hx ctx)
  | callResult _ ih => intro ctx; exact (ih ctx)


/-- Fundamental lemma of parametricity for the final operations, including open binder bodies. -/
theorem Derives.preserves {R : Relation A B} (ops : R.Laws) {q : Form} {a b}
    (h : Derives R q a b) : Form.Related R q a b :=
  h.interpret ops ⟨id, id⟩

/-- A proof that a kernel is built from the abstract operations, for arbitrary relations on
the arguments supplied by its binders. -/
def BuiltFromOperations {ps : List Param} {r : Scalar} (p : (C : Operations) → C.Proc ps r) : Prop :=
  ∀ (A B : Operations) (R : Relation A B), Derives R (.proc ps r) (p A) (p B)

theorem BuiltFromOperations.uniform {ps : List Param} {r : Scalar} {p : (C : Operations) → C.Proc ps r}
    (built : BuiltFromOperations p) : CdeTop.Uniform (fun C => p C.toOperations) :=
  fun A B R ops => (built A.toOperations B.toOperations R.operations).preserves ops.operations

end LeanGen.CdeTop.Operations
