import LeanGen.Cde.Relation

/-! Relational uniformity of tagless-final word expressions. The laws refer only to
operations exposed by the source interface. -/

set_option autoImplicit false

namespace LeanGen.Cde

abbrev WordExpression := (C : Cde) → C.Exp .closed .u64 → C.Exp .closed .u64

/-- Two interpretations agree on how to build integer ring expressions with related operands. -/
structure WordRingLaws (A B : Cde) (R : A.Exp .closed .u64 → B.Exp .closed .u64 → Prop) : Prop where
  lit (v : UInt64) : R (A.lit v) (B.lit v)
  add {a b x y} : R a x → R b y → R (A.add a b) (B.add x y)
  sub {a b x y} : R a x → R b y → R (A.sub a b) (B.sub x y)
  mul {a b x y} : R a x → R b y → R (A.mul a b) (B.mul x y)

theorem Relation.Laws.wordRing {A B : Cde} {R : Relation A B} (laws : R.Laws) :
    WordRingLaws A B (R.exp .closed .u64) where
  lit := (laws.num .u64).lit
  add ha hb := (laws.num .u64).add ha hb
  sub ha hb := (laws.num .u64).sub ha hb
  mul ha hb := (laws.num .u64).mul ha hb

/-- A word generator is uniform for these operations if it respects *every* relation closed
under them. This condition makes no reference to a compiler, evaluator, or return value. -/
def UniformWordRing (e : WordExpression) : Prop :=
  ∀ (A B : Cde) (R : A.Exp .closed .u64 → B.Exp .closed .u64 → Prop), WordRingLaws A B R →
    ∀ a b, R a b → R (e A a) (e B b)

theorem UniformWordRing.input : UniformWordRing (fun _ x => x) :=
  fun _ _ _ _ _ _ h => h

theorem UniformWordRing.lit (v : UInt64) : UniformWordRing (fun C _ => C.lit v) :=
  fun _ _ _ laws _ _ _ => laws.lit v

theorem UniformWordRing.add {e f : WordExpression} (he : UniformWordRing e) (hf : UniformWordRing f) :
    UniformWordRing (fun C x => C.add (e C x) (f C x)) :=
  fun A B R laws a b h => laws.add (he A B R laws a b h) (hf A B R laws a b h)

theorem UniformWordRing.sub {e f : WordExpression} (he : UniformWordRing e) (hf : UniformWordRing f) :
    UniformWordRing (fun C x => C.sub (e C x) (f C x)) :=
  fun A B R laws a b h => laws.sub (he A B R laws a b h) (hf A B R laws a b h)

theorem UniformWordRing.mul {e f : WordExpression} (he : UniformWordRing e) (hf : UniformWordRing f) :
    UniformWordRing (fun C x => C.mul (e C x) (f C x)) :=
  fun A B R laws a b h => laws.mul (he A B R laws a b h) (hf A B R laws a b h)

theorem UniformWordRing.comp {e f : WordExpression} (he : UniformWordRing e) (hf : UniformWordRing f) :
    UniformWordRing (fun C x => e C (f C x)) :=
  fun A B R laws a b h => he A B R laws _ _ (hf A B R laws a b h)

end LeanGen.Cde
